import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.SymmetricMonoidalSegal.Sanity
import Canon.Lemmas.CategoryTheory.BraidedTensorator
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.HoCatLineSegal
import Canon.Lemmas.HigherCat.HoCatLineTwisted
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherCat.HoMonoidalUnique
import Canon.Lemmas.HigherCat.LineGammaMonoidal
import Canon.Lemmas.HigherCat.LinePairs
import Canon.Lemmas.HigherCat.NUplePi
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal

/-!
# Tests of the symmetric monoidal structure induced by a Γ-object

The tests are run on two kinds of `Γ`-objects. The first is the `Γ`-object of a commutative
monoid `M`: its value at `⟨m⟩` has the `m`-tuples of elements of `M` as objects and only
identity arrows, so that the homotopy category of its value at `⟨1⟩` is the set `M` with only
identity morphisms, and a symmetric monoidal structure on it is a commutative monoid structure
on the set `M`. It tests what the definition says about objects. The second is the `Γ`-object
of the even and odd lines, whose homotopy category has two objects, each with the two signs as
automorphisms; it tests what the definition says about morphisms.

* Morphisms of `Γ`: `SegalGamma.ofFun g` has the prescribed values, every morphism is of this
  form, and the maps used in the definition are the fold map, the Segal morphisms and the map
  from `⟨0⟩` of the library.
* Existence: the homotopy category of the `Γ`-object of `M` is the set `M` with only identity
  morphisms, and it has an induced structure, whose tensor product is the addition
  (`exists_inducedComparisons_gammaOne`).
* Forced values: for every induced structure the tensor product of the objects `a` and `b` is
  the object `a + b` and the unit is the object `0` (`InducedComparisons.tensorObj_gammaOne`,
  `InducedComparisons.tensorUnit_gammaOne`), and these two conditions characterise the induced
  structures (`inducedComparisons_gammaOne_iff`).
* Uniqueness: two induced structures are identified by a braided monoidal structure on the
  identity functor (`InducedComparisons.nonempty_braided_id_gammaOne`).
* Source's kind: the `Γ`-object of `M` is a symmetric monoidal Segal space
  (`isSymmetricMonoidal_gammaOne`), and it satisfies the three conditions on homotopy categories
  of the general uniqueness below (`gammaOne_segal_hoCat`).
* Failure of the Segal condition: the `Γ`-object of pairs of distinct elements has one object
  over `⟨0⟩` and over `⟨1⟩` and three over `⟨2⟩`, and induces no structure
  (`not_inducedComparisons_properPairs`).
* Failure: the natural numbers have a structure whose tensor product is the maximum, with the
  same unit, and it is not induced by the `Γ`-object of the natural numbers under addition
  (`exists_not_inducedComparisons_gammaOne_max`).
* Lines: the homotopy category of the lines has two objects, each with two automorphisms, and
  an induced structure, in which the symmetry of the odd line with itself is the identity
  (`exists_inducedComparisons_lineGamma`). For every induced structure, of any `Γ`-object, the
  braiding at an object fixed by the exchange of the two elements of `⟨2⟩` is a transport
  isomorphism (`InducedComparisons.braiding_hom_eq_eqToHom`), so that the symmetry of the odd
  line with itself is the identity (`InducedComparisons.braiding_oddLine`). So the structure
  with the symmetry of the Koszul rule, in which the odd line is exchanged with itself by the
  sign `1`, is not induced (`exists_not_inducedComparisons_lineGamma`).
* Normalisation: on the lines, the condition over `⟨3⟩` makes the comparison with the span have
  the same sign at the pairs even, odd and even, even, and the condition on the left unitor makes
  the comparison of the units have that sign (`InducedComparisons.lineSgn_tensorIso_even_odd`,
  `InducedComparisons.lineSgn_unitIso`).
* Coherence over `⟨3⟩`: on the pairs of lines, with four objects, two families of comparisons that
  exhibit the same structure differ by signs that form a `2`-cocycle of the degrees
  (`InducedComparisons.pairSgn_sub_cocycle`).
* Uniqueness in general: let any two objects of the homotopy category of the value at `⟨0⟩` be
  joined by a morphism, let the two Segal morphisms give an equivalence from the homotopy
  category of the value at `⟨2⟩` to the pairs of objects of that of the value at `⟨1⟩`, and let
  every triple of such objects come from an object over `⟨3⟩`. Then two induced structures are
  identified by a braided monoidal structure on the identity functor
  (`InducedComparisons.nonempty_braided_id`); the proof uses the conditions on the associators,
  the braidings and the left unitors. The `Γ`-object of the lines is a symmetric monoidal Segal
  space with these properties (`lineGamma_segal_hoCat`), and so is the `Γ`-object of `M`: their
  induced structures exist and are determined (`exists_inducedComparisons_gammaOne_unique`,
  `exists_inducedComparisons_lineGamma_unique`).
* Invariance: a structure that is identified with an induced one by a braided monoidal
  structure on the identity functor is induced, for every `Γ`-object
  (`InducedComparisons.of_braided_id`). So under the conditions of the general uniqueness the
  induced structures form one isomorphism class (`InducedComparisons.iff_nonempty_braided_id`);
  on the lines they are the structures isomorphic to that of the commutative monoid of the
  lines (`inducedComparisons_lineSymmetric`, `inducedComparisons_lineGamma_iff`). One of them has
  an associativity constraint, a left unit constraint and a symmetry that are not transport
  isomorphisms (`exists_inducedComparisons_lineGamma_twisted`).
* The structure of a symmetric monoidal Segal space (`hoSymmMonoidal`): its tensor product is
  the inverse of the Segal equivalence followed by the fold
  (`hoSymmMonoidal_tensor_iso_inverse_fold`), the structures read off the same space are exactly
  those braided isomorphic to it by the identity (`hoSymmMonoidal_unique`), maps of Segal spaces
  give braided functors (`hoSymmMonoidal_braided_map`); on `M` it is addition with `0`
  (`hoSymmMonoidal_gammaOne`), on the natural numbers it is not the maximum
  (`hoSymmMonoidal_gammaOne_ne_max`), and on the lines it exchanges two odd lines without a sign
  (`hoSymmMonoidal_lineGamma`).
* Right unitor: the definition constrains the left unitor only, and the right unitor of an
  induced structure is then given by the same comparisons
  (`InducedComparisons.exists_rightUnitor_hom`).
* Dwyer–Kan equivalences: if the Segal maps are only Dwyer–Kan equivalences, then the completion is
  symmetric monoidal, has the same homotopy category and induces a structure on it
  (`exists_inducedComparisons_of_isCompletion`). The category with two objects and exactly one
  arrow between any two of them, constant over `Γ`, is such a case. There the definition does not
  apply, but a structure with the same comparisons exists, and only one up to a braided identity
  functor (`exists_comparisons_codiscrete_bool`).
-/

namespace HigherCat

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite NUpleSimplicialSpace

/-! ### Morphisms of `Γ` with prescribed values -/

/-- A morphism of `Γ` with prescribed values sends the base point to the base point. -/
theorem SegalGamma.ofFun_hom_zero {m m' : ℕ} (g : Fin m → Fin (m' + 1)) :
    (SegalGamma.ofFun g).hom.toFun 0 = 0 :=
  rfl

/-- A morphism of `Γ` with prescribed values takes these values. -/
theorem SegalGamma.ofFun_hom_succ {m m' : ℕ} (g : Fin m → Fin (m' + 1)) (β : Fin m) :
    (SegalGamma.ofFun g).hom.toFun β.succ = g β :=
  rfl

/-- Every morphism of `Γ` is the morphism with its values. -/
theorem SegalGamma.ofFun_hom_toFun_succ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m') :
    SegalGamma.ofFun (fun β : Fin m => f.hom.toFun β.succ) = f :=
  SegalGamma.hom_ext fun j => by
    refine Fin.cases ?_ (fun β => rfl) j
    exact f.hom.map_point.symm

/-- The morphism from `⟨2⟩` to `⟨1⟩` with both values `1` is the fold map. -/
theorem SegalGamma.ofFun_one_one : SegalGamma.ofFun ![1, 1] = SegalGamma.fold :=
  SegalGamma.hom_ext (by decide)

/-- The values of the morphism from `⟨2⟩` to `⟨1⟩` with both values `1`. -/
theorem SegalGamma.ofFun_one_one_hom_toFun :
    (SegalGamma.ofFun (m' := 1) ![1, 1]).hom.toFun = Fin.cases 0 ![1, 1] :=
  rfl

/-- The morphism from `⟨m⟩` to `⟨1⟩` with value `1` at `β` and the base point elsewhere is the
Segal morphism `γ_β`. -/
theorem SegalGamma.ofFun_ite_eq_segalMorphism (m : ℕ) (β : Fin m) :
    SegalGamma.ofFun (fun j : Fin m => if j = β then 1 else 0) =
      SegalGamma.segalMorphism m β :=
  SegalGamma.hom_ext fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · change (0 : Fin 2) = if (0 : Fin (m + 1)).val = β.succ.val then 1 else 0
      rw [if_neg]
      exact fun h => Nat.succ_ne_zero β.val (by simpa using h.symm)
    · change (if i = β then (1 : Fin 2) else 0) = if i.succ.val = β.succ.val then 1 else 0
      by_cases h : i = β
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg fun h' => h (Fin.succ_injective _ (Fin.ext h'))]

/-- The morphism from `⟨0⟩` to `⟨1⟩` is the one used for the Γ-object of a monoid. -/
theorem SegalGamma.unitHom_one : SegalGamma.unitHom (1 : ℕ) = SegalGamma.fromZero :=
  SegalGamma.hom_ext (by decide)

/-! ### A functor out of `Γ` that is not a symmetric monoidal Segal space -/

section Pairs

/-- A pair of elements of `⟨m⟩` is proper if both differ from the base point and from each
other. -/
abbrev IsProperPair {m : ℕ} (q : Fin (m + 1) × Fin (m + 1)) : Prop :=
  q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2

/-- A pair that is not proper is collapsed to the pair of base points. -/
def collapsePair {m : ℕ} (q : Fin (m + 1) × Fin (m + 1)) : Fin (m + 1) × Fin (m + 1) :=
  if IsProperPair q then q else (0, 0)

/-- Collapsing twice is collapsing once. -/
theorem collapsePair_collapsePair {m : ℕ} (q : Fin (m + 1) × Fin (m + 1)) :
    collapsePair (collapsePair q) = collapsePair q := by
  by_cases h : IsProperPair q
  · rw [show collapsePair q = q from if_pos h]
    exact if_pos h
  · rw [show collapsePair q = (0, 0) from if_neg h]
    exact if_neg fun h' => h'.1 rfl

/-- Collapsing commutes with pushing forward along a pointed map. -/
theorem collapsePair_map_collapsePair {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (hf : f 0 = 0)
    (q : Fin (m + 1) × Fin (m + 1)) :
    collapsePair (f (collapsePair q).1, f (collapsePair q).2) = collapsePair (f q.1, f q.2) := by
  by_cases h : IsProperPair q
  · rw [show collapsePair q = q from if_pos h]
  · have h' : ¬ IsProperPair (f q.1, f q.2) := fun hp =>
      h ⟨fun e => hp.1 (by simp [e, hf]), fun e => hp.2.1 (by simp [e, hf]),
        fun e => hp.2.2 (by simp [e])⟩
    rw [show collapsePair q = (0, 0) from if_neg h]
    refine (if_neg fun hp => hp.1 hf).trans (if_neg h').symm

/-- The ordered pairs of distinct elements of `⟨m⟩`, with one base point. -/
abbrev ProperPair (m : ℕ) : Type :=
  {q : Fin (m + 1) × Fin (m + 1) // collapsePair q = q}

/-- The `Γ`-set of ordered pairs of distinct elements, with one base point: its values at `⟨0⟩`
and `⟨1⟩` have one element and its value at `⟨2⟩` has three. -/
def properPairs : SegalGamma ⥤ Type where
  obj m := ProperPair m
  map f := ↾fun q => ⟨collapsePair (f.hom.toFun q.1.1, f.hom.toFun q.1.2),
    collapsePair_collapsePair _⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact Subtype.ext q.2
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact Subtype.ext (collapsePair_map_collapsePair g.hom.toFun g.hom.map_point
      (f.hom.toFun q.1.1, f.hom.toFun q.1.2)).symm

/-- The `Γ`-object with discrete levels of the pairs of distinct elements. -/
abbrev properPairsGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  properPairs ⋙ discrete ⋙ discreteSpace

/-- The value at `⟨2⟩` of the pairs of distinct elements has more than one object. -/
theorem exists_ne_properPairs_two : ∃ p q : ProperPair 2, p ≠ q :=
  ⟨⟨(0, 0), by decide⟩, ⟨(1, 2), by decide⟩, by decide⟩

/-- An induced structure needs the Segal condition: the homotopy category of `A⟨2⟩` is then the
category of pairs of objects of that of `A⟨1⟩`. -/
theorem InducedComparisons.isEquivalence_segalPair
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) :
    ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence :=
  h.elim fun c => Bridge.isEquivalence_segalPair c.isSymmetricMonoidal

/-- For the pairs of distinct elements the homotopy category of the value at `⟨2⟩` is not the
category of pairs of objects of that at `⟨1⟩`: the one has three objects that are pairwise
not isomorphic, the other one object. -/
theorem not_isEquivalence_segalPair_properPairs :
    ¬ ((hoCat.map (properPairsGamma.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (properPairsGamma.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence := by
  intro hE
  obtain ⟨p, q, hpq⟩ := exists_ne_properPairs_two
  have : Subsingleton (ProperPair 1) := ⟨by decide⟩
  have h1 : ∀ a b : hoCat (properPairsGamma.obj (1 : ℕ)), a = b := fun a b => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 a
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 b
    exact congrArg hoCat.mk (Subsingleton.elim (α := ProperPair 1) x y)
  let e := Functor.preimageIso
    ((hoCat.map (properPairsGamma.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (properPairsGamma.map (SegalGamma.segalMorphism 2 1))))
    (eqToIso (Prod.ext (h1 _ _) (h1 _ _)) : _ ≅ _)
      (X := hoCat.mk (X := properPairsGamma.obj (2 : ℕ)) p)
      (Y := hoCat.mk (X := properPairsGamma.obj (2 : ℕ)) q)
  exact hpq (hoCat.mk_bijective.1
    (hoCat.exists_eq_eqToHom_of_discrete (properPairs.obj (2 : ℕ)) e.hom).1)

/-- No symmetric monoidal structure is induced by the pairs of distinct elements, although the
homotopy category of its value at `⟨1⟩` has one object and one morphism, so that every
comparison and every coherence condition could be met. -/
theorem not_inducedComparisons_properPairs
    [MonoidalCategory (hoCat (properPairsGamma.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (properPairsGamma.obj (1 : ℕ)))] :
    ¬ Nonempty (InducedComparisons properPairsGamma) := fun h =>
  not_isEquivalence_segalPair_properPairs (InducedComparisons.isEquivalence_segalPair h)

end Pairs


/-! ### The Γ-object of a commutative monoid -/

section GammaMonoid

variable (M : Type u) [AddCommMonoid M]

/-- The Γ-object of a commutative monoid is of the source's kind, a symmetric monoidal Segal
space: its values are constant diagrams of discrete spaces and its Segal maps are bijections. -/
theorem isSymmetricMonoidal_gammaOne : IsSymmetricMonoidal (gammaOne M) :=
  ⟨fun m => show IsNFoldSegal ((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj
      (discrete.obj (Fin m → M))) from
      ⟨fun _ _ => (isSegalSpace_const_iff _).2 (discrete_kanComplex _),
        fun _ _ _ => isWeakEquivalence_id _⟩,
    fun m l => isWeakEquivalence_pi_lift_gammaMonoid _ m l⟩

/-- The tensor product of an induced structure is forced on objects. For every symmetric
monoidal structure on the homotopy category of the Γ-object of a commutative monoid `M` that is
induced by the Γ-object, the tensor product of the objects given by `a` and `b` is the object
given by `a + b`. -/
theorem InducedComparisons.tensorObj_gammaOne [MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ)))] (h : Nonempty (InducedComparisons (gammaOne M)))
    (a b : M) :
    hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => a) ⊗
        hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => b) =
      hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => a + b) := by
  obtain ⟨⟨-, τ, -, -⟩⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := gammaPush_pair M ![a, b]
  obtain ⟨key, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M)
    (τ.hom.app (hoCat.mk (X := (gammaOne M).obj (2 : ℕ)) ![a, b]))
  change hoCat.mk (X := (gammaOne M).obj (1 : ℕ))
        (gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 0).hom.toFun ![a, b]) ⊗
      hoCat.mk (X := (gammaOne M).obj (1 : ℕ))
        (gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 1).hom.toFun ![a, b]) =
    hoCat.mk (X := (gammaOne M).obj (1 : ℕ))
      (gammaPush (m := 2) (k := 1) (Fin.cases 0 ![1, 1]) ![a, b])
    at key
  rw [h₁, h₂, h₃] at key
  exact key

/-- The unit of an induced structure is forced. For every symmetric monoidal structure on the
homotopy category of the Γ-object of a commutative monoid `M` that is induced by the Γ-object,
the unit object is the object given by `0`, the image of the object of the value at `⟨0⟩`. -/
theorem InducedComparisons.tensorUnit_gammaOne [MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ)))] (h : Nonempty (InducedComparisons (gammaOne M))) :
    𝟙_ (hoCat ((gammaOne M).obj (1 : ℕ))) =
      hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => 0) := by
  obtain ⟨⟨-, -, ε, -⟩⟩ := h
  obtain ⟨key, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M)
    (ε.hom.app (hoCat.mk (X := (gammaOne M).obj (0 : ℕ)) (fun j => j.elim0)))
  refine key.trans (congrArg hoCat.mk (funext fun j => ?_))
  change gammaPush (m := 0) (k := 1) (SegalGamma.unitHom (1 : ℕ)).hom.toFun
    (fun j => j.elim0) j = 0
  simp [gammaPush]

/-- The induced structures on the source's kind of example. A symmetric monoidal structure on
the homotopy category of the Γ-object of a commutative monoid `M` is induced by the Γ-object
exactly when its tensor product of objects is the addition of `M` and its unit object is the
object given by `0`. -/
theorem inducedComparisons_gammaOne_iff [MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ)))] :
    Nonempty (InducedComparisons (gammaOne M)) ↔
      (∀ a b : M, hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => a) ⊗
          hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => b) =
        hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => a + b)) ∧
      𝟙_ (hoCat ((gammaOne M).obj (1 : ℕ))) =
        hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => 0) := by
  refine ⟨fun h => ⟨InducedComparisons.tensorObj_gammaOne M h, InducedComparisons.tensorUnit_gammaOne M h⟩, fun ⟨ht, hu⟩ => ?_⟩
  have hsub : ∀ p q : hoCat ((gammaOne M).obj (1 : ℕ)), Subsingleton (p ⟶ q) := fun p q =>
    hoCat.subsingleton_hom_of_discrete (Fin 1 → M) p q
  refine ⟨⟨isSymmetricMonoidal_gammaOne M, NatIso.ofComponents (fun T => eqToIso ?_)
      (fun _ => Subsingleton.elim _ _),
    NatIso.ofComponents (fun T => eqToIso ?_) (fun _ => Subsingleton.elim _ _),
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩⟩
  · obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 T
    obtain ⟨h₁, h₂, h₃⟩ := gammaPush_pair M t
    change hoCat.mk (X := (gammaOne M).obj (1 : ℕ))
        (gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 0).hom.toFun t) ⊗
          hoCat.mk (X := (gammaOne M).obj (1 : ℕ))
            (gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 1).hom.toFun t) =
      hoCat.mk (X := (gammaOne M).obj (1 : ℕ))
        (gammaPush (m := 2) (k := 1) (Fin.cases 0 ![1, 1]) t)
    rw [h₁, h₂, h₃]
    exact ht (t 0) (t 1)
  · obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 T
    change 𝟙_ (hoCat ((gammaOne M).obj (1 : ℕ))) = hoCat.mk (X := (gammaOne M).obj (1 : ℕ))
        (gammaPush (m := 0) (k := 1) (SegalGamma.unitHom (1 : ℕ)).hom.toFun t)
    refine hu.trans (congrArg hoCat.mk (funext fun j => ?_))
    simp [gammaPush]

/-- Existence on the source's kind of example. The homotopy category of the Γ-object of a
commutative monoid `M` has the elements of `M` as objects and only identity morphisms: there is
at most one morphism between two objects, and none unless they are equal. It has a symmetric
monoidal structure induced by the Γ-object, whose tensor product is the addition of `M`. -/
theorem exists_inducedComparisons_gammaOne :
    Function.Bijective (fun a : M => hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => a) ∧
      (∀ p q : hoCat ((gammaOne M).obj (1 : ℕ)),
        Subsingleton (p ⟶ q) ∧ (Nonempty (p ⟶ q) → p = q)) ∧
      ∃ (m : MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ))))
        (s : @SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ))) _ m),
        (∀ a b : M, @tensorObj _ _ m.toMonoidalCategoryStruct
            (hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => a)
            (hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => b) =
          hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => a + b) ∧
        Nonempty (@InducedComparisons 0 (gammaOne M) m s) := by
  refine ⟨⟨fun a b h => congrFun (hoCat.mk_bijective.1 h) 0, fun p => ?_⟩, fun p q =>
    ⟨hoCat.subsingleton_hom_of_discrete (Fin 1 → M) p q, fun ⟨f⟩ =>
      (hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M) f).1⟩,
    gammaOneMonoidal M (· + ·) 0 add_assoc add_comm zero_add,
    gammaOneSymmetric M (· + ·) 0 add_assoc add_comm zero_add, fun a b => rfl, ?_⟩
  · obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 p
    exact ⟨t 0, congrArg hoCat.mk (funext fun j => by rw [Subsingleton.elim j 0])⟩
  · exact (@inducedComparisons_gammaOne_iff M _
      (gammaOneMonoidal M (· + ·) 0 add_assoc add_comm zero_add)
      (gammaOneSymmetric M (· + ·) 0 add_assoc add_comm zero_add)).2 ⟨fun a b => rfl, rfl⟩

/-- The induced structure is determined. A symmetric monoidal structure on the homotopy
category of the Γ-object of a commutative monoid `M` that is induced by the Γ-object is
identified with every other one, given by `m'` and `s'`, that is induced: the identity functor,
from the homotopy category with the first structure to the homotopy category with the second,
has a braided monoidal structure. -/
theorem InducedComparisons.nonempty_braided_id_gammaOne
    [m : MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ)))] (h : Nonempty (InducedComparisons (gammaOne M)))
    (m' : MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ))))
    (s' : @SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ))) _ m')
    (h' : Nonempty (@InducedComparisons 0 (gammaOne M) m' s')) :
    Nonempty (@Functor.Braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
      (𝟭 (hoCat ((gammaOne M).obj (1 : ℕ))))) := by
  refine nonempty_braided_id_of_thin (hoCat.subsingleton_hom_of_discrete (Fin 1 → M)) m m' _ _
    (fun p q => ?_) ?_
  · obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
    have ha : a = fun _ => a 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have hb : b = fun _ => b 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [ha, hb]
    exact (@InducedComparisons.tensorObj_gammaOne M _ m s h (a 0) (b 0)).trans
      (@InducedComparisons.tensorObj_gammaOne M _ m' s' h' (a 0) (b 0)).symm
  · exact (@InducedComparisons.tensorUnit_gammaOne M _ m s h).trans
      (@InducedComparisons.tensorUnit_gammaOne M _ m' s' h').symm

/-- The Γ-object of a commutative monoid satisfies the Segal conditions on homotopy categories
under which the induced structure is determined (`InducedComparisons.nonempty_braided_id`): the
homotopy category of its value at `⟨0⟩` has one object, the two Segal morphisms give an
equivalence from the homotopy category of its value at `⟨2⟩` to the pairs of objects of the
homotopy category of its value at `⟨1⟩`, and every triple of such objects is the triple of
images of an object over `⟨3⟩`. -/
theorem gammaOne_segal_hoCat :
    (∀ p q : hoCat ((gammaOne M).obj (0 : ℕ)), Nonempty (p ⟶ q)) ∧
      ((hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 2 1)))).IsEquivalence ∧
      ∀ X Y Z : hoCat ((gammaOne M).obj (1 : ℕ)), ∃ T : hoCat ((gammaOne M).obj (3 : ℕ)),
        Nonempty ((hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 3 0))).obj T ≅ X) ∧
        Nonempty ((hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 3 1))).obj T ≅ Y) ∧
        Nonempty ((hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 3 2))).obj T ≅ Z) := by
  have hobj : ∀ (m : ℕ) (β : Fin m) (t : Fin m → M),
      (hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism m β))).obj
          (hoCat.mk (X := (gammaOne M).obj m) t) =
        hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => t β := fun m β t =>
    congrArg hoCat.mk (funext fun j => gammaPush_segalMorphism m β t j)
  have hone : ∀ a : Fin 1 → M, a = fun _ => a 0 := fun a =>
    funext fun j => by rw [Subsingleton.elim j 0]
  refine ⟨fun p q => ?_, ?_, fun X Y Z => ?_⟩
  · obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
    have hab : a = b := funext fun j => j.elim0
    exact ⟨eqToHom (congrArg hoCat.mk hab)⟩
  · have hsub₂ := hoCat.subsingleton_hom_of_discrete (Fin 2 → M)
    refine { faithful := ⟨fun {p q} f g _ => (hsub₂ p q).elim f g⟩
             full := ⟨fun {p q} φ => ?_⟩
             essSurj := ⟨fun Y => ?_⟩ }
    · obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
      obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
      obtain ⟨e₁, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M) φ.1
      obtain ⟨e₂, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M) φ.2
      have e₁' := congrFun
        (hoCat.mk_bijective.1 ((hobj 2 0 a).symm.trans (e₁.trans (hobj 2 0 b)))) 0
      have e₂' := congrFun
        (hoCat.mk_bijective.1 ((hobj 2 1 a).symm.trans (e₂.trans (hobj 2 1 b)))) 0
      have hab : a = b := funext fun j => by fin_cases j <;> assumption
      subst hab
      refine ⟨𝟙 _, ?_⟩
      have := hoCat.subsingleton_hom_of_discrete (Fin 1 → M)
      exact Prod.hom_ext ((this _ _).elim _ _) ((this _ _).elim _ _)
    · obtain ⟨a, ha⟩ := hoCat.mk_bijective.2 Y.1
      obtain ⟨b, hb⟩ := hoCat.mk_bijective.2 Y.2
      refine ⟨hoCat.mk (X := (gammaOne M).obj (2 : ℕ)) ![a 0, b 0], ⟨eqToIso ?_⟩⟩
      refine Prod.ext ?_ ?_
      · exact (hobj 2 0 _).trans ((congrArg hoCat.mk (hone a).symm).trans ha)
      · exact (hobj 2 1 _).trans ((congrArg hoCat.mk (hone b).symm).trans hb)
  · obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 X
    obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 Y
    obtain ⟨c, rfl⟩ := hoCat.mk_bijective.2 Z
    refine ⟨hoCat.mk (X := (gammaOne M).obj (3 : ℕ)) ![a 0, b 0, c 0], ⟨eqToIso ?_⟩,
      ⟨eqToIso ?_⟩, ⟨eqToIso ?_⟩⟩
    · exact (hobj 3 0 _).trans (congrArg hoCat.mk (hone a).symm)
    · exact (hobj 3 1 _).trans (congrArg hoCat.mk (hone b).symm)
    · exact (hobj 3 2 _).trans (congrArg hoCat.mk (hone c).symm)

end GammaMonoid

/-! ### A symmetric monoidal structure that is not induced -/

/-- A symmetric monoidal structure that is not induced. The natural numbers under addition give
a Γ-object whose homotopy category is the set of natural numbers with only identity morphisms.
The maximum is another commutative monoid structure on this set, with the same neutral
element: there is a symmetric monoidal structure on the homotopy category whose tensor product
of objects is the maximum and whose unit is `0`, and it is not induced by the Γ-object, since
the maximum of `1` and `1` is not `1 + 1`. -/
theorem exists_not_inducedComparisons_gammaOne_max :
    ∃ (m : MonoidalCategory (hoCat ((gammaOne ℕ).obj (1 : ℕ))))
      (s : @SymmetricCategory (hoCat ((gammaOne ℕ).obj (1 : ℕ))) _ m),
      (∀ a b : ℕ, @tensorObj _ _ m.toMonoidalCategoryStruct
          (hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) fun _ => a)
          (hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) fun _ => b) =
        hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) fun _ => (max a b : ℕ)) ∧
      @tensorUnit _ _ m.toMonoidalCategoryStruct =
        hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) (fun _ => 0) ∧
      ¬ Nonempty (@InducedComparisons 0 (gammaOne ℕ) m s) := by
  refine ⟨gammaOneMonoidal ℕ maxTuple 0 maxTuple_laws.1 maxTuple_laws.2.1 maxTuple_laws.2.2,
    gammaOneSymmetric ℕ maxTuple 0 maxTuple_laws.1 maxTuple_laws.2.1 maxTuple_laws.2.2,
    fun a b => rfl, rfl, fun h => ?_⟩
  have key := @InducedComparisons.tensorObj_gammaOne ℕ _
    (gammaOneMonoidal ℕ maxTuple 0 maxTuple_laws.1 maxTuple_laws.2.1 maxTuple_laws.2.2)
    (gammaOneSymmetric ℕ maxTuple 0 maxTuple_laws.1 maxTuple_laws.2.1 maxTuple_laws.2.2) h 1 1
  have h' : maxTuple (fun _ => 1) (fun _ => 1) = fun _ => 1 + 1 :=
    hoCat.mk_bijective.1 key
  exact absurd (congrFun h' 0) (by decide)

/-! ### The even and odd lines: the conditions on morphisms -/

/-- The odd line, an object of the homotopy category of the value at `⟨1⟩` of the Γ-object of
the even and odd lines. -/
abbrev oddLine : hoCat (lineGamma.obj (1 : ℕ)) :=
  lineObj fun _ => (1, 0)

/-- The pair of two odd lines, an object over `⟨2⟩`. -/
def oddPair : hoCat (lineGamma.obj (2 : ℕ)) :=
  lineObj ![(1, 0), (1, 0)]

/-- The exchange of the two elements of `⟨2⟩` fixes the pair of two odd lines. -/
theorem hoCat_map_swap_oddPair :
    (hoCat.map (lineGamma.map (SegalGamma.ofFun ![2, 1]))).obj oddPair = oddPair := by
  refine congrArg lineObj (funext fun j => ?_)
  fin_cases j <;> rfl

/-- The structure of the commutative monoid of the lines is induced: the tensor product adds
the degrees of lines and the signs of morphisms, and the associator, the unitors and the
symmetry have sign `0`. -/
theorem inducedComparisons_lineSymmetric :
    Nonempty (@InducedComparisons 0 lineGamma lineMonoidal lineSymmetric) := by
  refine ⟨@InducedComparisons.mk _ lineGamma lineMonoidal lineSymmetric
    isSymmetricMonoidal_lineGamma (lineTensorIso _ SegalGamma.ofFun_one_one_hom_toFun)
    (lineUnitIso (SegalGamma.unitHom (1 : ℕ)))
    (fun T => lineHom_ext ?_) (fun T => lineHom_ext ?_) (fun X => lineHom_ext ?_)⟩
  · simp [tensorIsoAt, hoGammaCompIso, lineSgn_comp, lineSgn_whiskerLeft,
      lineSgn_whiskerRight, lineSgn_tensorHom, lineSgn_associator_hom, lineSgn_eqToHom,
      lineTensorIso_hom_app]
  · simp [tensorIsoAt, hoGammaCompIso, lineSgn_comp, lineSgn_tensorHom, lineSgn_eqToHom,
      lineTensorIso_hom_app, lineSgn_braiding_hom]
  · simp [tensorIsoAt, hoGammaCompIso, hoGammaIdIso, lineSgn_comp, lineSgn_tensorHom,
      lineSgn_eqToHom, lineTensorIso_hom_app, lineUnitIso_hom_app,
      lineSgn_leftUnitor_hom]

/-- Existence on an example with automorphisms. The homotopy category of the Γ-object of the
even and odd lines has two objects, the lines of degree `0` and `1`; there are no morphisms
between different objects, and the endomorphisms of each object are the two signs. It has a
symmetric monoidal structure induced by the Γ-object, and in it the symmetry of the odd line
with itself is the identity. -/
theorem exists_inducedComparisons_lineGamma :
    Function.Bijective (fun d : ZMod 2 => lineObj (m := 1) fun _ => (d, 0)) ∧
      (∀ p q : hoCat (lineGamma.obj (1 : ℕ)), Nonempty (p ⟶ q) → p = q) ∧
      (∀ p : hoCat (lineGamma.obj (1 : ℕ)), Nonempty ((p ⟶ p) ≃ ZMod 2)) ∧
      ∃ (m : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ))))
        (s : @SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) _ m),
        Nonempty (@InducedComparisons 0 lineGamma m s) ∧
          (@BraidedCategory.braiding _ _ m s.toBraidedCategory oddLine oddLine).hom = 𝟙 _ := by
  refine ⟨⟨fun d d' h => congrArg (fun t : Fin 1 → ZMod 2 × signCocycles 0 => (t 0).1)
      (hoCat.mk_bijective.1 h), fun p => ?_⟩, fun p q ⟨f⟩ => eq_of_lineHom f, fun p =>
    ⟨{  toFun := fun f => lineSgn 0 f
        invFun := fun s => lineLoop p s
        left_inv := fun f => lineHom_ext (lineSgn_lineLoop p _)
        right_inv := fun s => lineSgn_lineLoop p s }⟩,
    lineMonoidal, lineSymmetric, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 p
    refine ⟨(t 0).1, congrArg hoCat.mk (funext fun j => ?_)⟩
    rw [Subsingleton.elim j 0]
    exact Prod.ext rfl (signCocycles.eq_zero _).symm
  · exact inducedComparisons_lineSymmetric
  · exact lineHom_ext ((lineSgn_braiding_hom _ _).trans (lineSgn_id 0 _).symm)

/-- The tensor product of two transport isomorphisms is a transport isomorphism. -/
theorem eqToHom_tensorHom_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X X' Y Y' : C} (h₁ : X = X') (h₂ : Y = Y') :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ tensorObj h₁ h₂) := by
  subst h₁
  subst h₂
  simp

/-- The braiding of an induced structure is forced on the objects fixed by the exchange. Let
`T` be an object over `⟨2⟩` that the functor induced by the exchange of the two elements of
`⟨2⟩` fixes. Then its images under the two Segal morphisms are the same object, and for every
induced structure the braiding of this object with itself is the transport isomorphism. -/
theorem InducedComparisons.braiding_hom_eq_eqToHom {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) (T : hoCat (A.obj (2 : ℕ)))
    (hT : (hoCat.map (A.map (SegalGamma.ofFun ![2, 1]))).obj T = T) :
    ∃ e : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T =
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T,
      (β_ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
          ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)).hom =
        eqToHom (congrArg₂ tensorObj e e.symm) := by
  obtain ⟨⟨-, τ, -, -, hbraid, -⟩⟩ := h
  have key := hbraid T
  simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom,
    Iso.symm_hom, eqToIso.hom, eqToIso.inv] at key
  have aux : ∀ (S : hoCat (A.obj (2 : ℕ))) (_ : S = T)
      (e₁ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T =
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj S)
      (e₂ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T =
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj S)
      (e₃ : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj S =
        (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj T),
      (β_ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
          ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)).hom ≫
        (eqToHom e₁ ⊗ₘ eqToHom e₂) ≫ τ.hom.app S ≫ eqToHom e₃ = τ.hom.app T →
      ∃ e : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T =
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T,
        (β_ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
            ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)).hom =
          eqToHom (congrArg₂ tensorObj e e.symm) := by
    intro S hS
    subst hS
    intro e₁ e₂ e₃ k
    refine ⟨e₂, ?_⟩
    rw [eqToHom_tensorHom_eqToHom, eqToHom_refl, Category.comp_id, ← Category.assoc] at k
    have k' := (cancel_mono (τ.hom.app S)).1 (k.trans (Category.id_comp _).symm)
    exact ((comp_eqToHom_iff _ _ _).1 k').trans (Category.id_comp _)
  exact aux _ hT _ _ _ key

/-- The symmetry of the odd line is forced. For every symmetric monoidal structure on the
homotopy category of the lines that is induced by the Γ-object of the lines, a commutative
monoid, the symmetry of the odd line with itself is the identity. -/
theorem InducedComparisons.braiding_oddLine [MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ)))] (h : Nonempty (InducedComparisons lineGamma)) :
    (β_ oddLine oddLine).hom = 𝟙 (oddLine ⊗ oddLine) := by
  obtain ⟨e, he⟩ := InducedComparisons.braiding_hom_eq_eqToHom h oddPair hoCat_map_swap_oddPair
  obtain ⟨h₁, h₂, -⟩ := gammaPush_pair (ZMod 2 × signCocycles 0) ![(1, 0), (1, 0)]
  have hP : (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).obj oddPair = oddLine :=
    congrArg lineObj h₁
  have hQ : (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1))).obj oddPair = oddLine :=
    congrArg lineObj h₂
  generalize (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).obj oddPair = P
    at hP e he
  generalize (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1))).obj oddPair = Q
    at hQ e he
  subst hP
  subst hQ
  exact he.trans (eqToHom_refl _ _)

/-- A symmetric monoidal structure that is not induced, on an example with automorphisms. The
homotopy category of the lines has a symmetric monoidal structure in which the symmetry of the
odd line with itself is not the identity, the structure with the symmetry of the Koszul rule;
it is not induced by the Γ-object of the lines. -/
theorem exists_not_inducedComparisons_lineGamma :
    ∃ (m : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ))))
      (s : @SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) _ m),
      (@BraidedCategory.braiding _ _ m s.toBraidedCategory oddLine oddLine).hom ≠ 𝟙 _ ∧
        ¬ Nonempty (@InducedComparisons 0 lineGamma m s) := by
  have hne : (@BraidedCategory.braiding _ _ lineMonoidal lineSuperSymmetric.toBraidedCategory
      oddLine oddLine).hom ≠ 𝟙 _ := fun h => by
    have key := congrArg (lineSgn 0) h
    rw [lineSgn_superBraiding_hom, lineSgn_id] at key
    exact absurd key (by decide)
  exact ⟨lineMonoidal, lineSuperSymmetric, hne, fun h =>
    hne (@InducedComparisons.braiding_oddLine lineMonoidal lineSuperSymmetric h)⟩

/-! ### The induced structure is determined -/

/-- The induced structure is determined, for a Γ-object that satisfies the Segal conditions on
homotopy categories. Let `A` be a functor out of `Γ` such that any two objects of the homotopy
category of `A⟨0⟩` are joined by a morphism, the functor from the homotopy category of `A⟨2⟩` to
the pairs of objects of the homotopy category of `A⟨1⟩` given by the two Segal morphisms is an
equivalence, and every triple of objects of the homotopy category of `A⟨1⟩` is, up to
isomorphism, the triple of the images under the three Segal morphisms of an object over `⟨3⟩`.
Then a symmetric monoidal structure induced by `A` is identified with every other one, given by
`m'` and `s'`, that is induced: the identity functor, from the homotopy category with the first
structure to the homotopy category with the second, has a braided monoidal structure. The
condition on the associators gives the compatibility of the comparison of the two tensor
products with the associators, the condition on the braidings the compatibility with the
symmetries, and the condition on the left unitors the compatibility with the units. -/
theorem InducedComparisons.nonempty_braided_id {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    [m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) (m' : MonoidalCategory (hoCat (A.obj (1 : ℕ))))
    (s' : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ m') (h' : Nonempty (@InducedComparisons n A m' s'))
    (h₀ : ∀ p q : hoCat (A.obj (0 : ℕ)), Nonempty (p ⟶ q))
    (h₂ : ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence)
    (h₃ : ∀ X Y Z : hoCat (A.obj (1 : ℕ)), ∃ T : hoCat (A.obj (3 : ℕ)),
      Nonempty ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T ≅ X) ∧
      Nonempty ((hoCat.map (A.map (SegalGamma.segalMorphism 3 1))).obj T ≅ Y) ∧
      Nonempty ((hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T ≅ Z)) :
    Nonempty (@Functor.Braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
      (𝟭 (hoCat (A.obj (1 : ℕ))))) := by
  obtain ⟨⟨hA, τ, ε, hα, hβ, hu⟩⟩ := h
  obtain ⟨⟨-, τ', ε', hα', hβ', hu'⟩⟩ := h'
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let W := (Functor.whiskeringLeft _ _ (hoCat (A.obj (1 : ℕ)))).obj P
  have : W.IsEquivalence := inferInstance
  -- the comparison of the two tensor products
  let ν : @tensor _ _ m' ≅ @tensor _ _ m := W.preimageIso (τ' ≪≫ τ.symm)
  have hν : ∀ T : hoCat (A.obj (2 : ℕ)),
      ν.hom.app (P.obj T) = τ'.hom.app T ≫ τ.inv.app T := fun T =>
    congrArg (fun θ => NatTrans.app θ T) (W.map_preimage (τ' ≪≫ τ.symm).hom)
  have hμ : ∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
      @tensorHom _ _ m'.toMonoidalCategoryStruct _ _ _ _ f g ≫ ν.hom.app (X', Y') =
        ν.hom.app (X, Y) ≫ @tensorHom _ _ m.toMonoidalCategoryStruct _ _ _ _ f g :=
    fun f g => ν.hom.naturality (Prod.mkHom f g)
  -- it carries the comparisons along a morphism into `⟨2⟩` to each other
  have K : ∀ {k : SegalGamma} (f : k ⟶ (2 : ℕ)) {a b c : k ⟶ (1 : ℕ)}
      (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
      (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj k)),
      ν.hom.app ((hoCat.map (A.map a)).obj T, (hoCat.map (A.map b)).obj T) ≫
          (@tensorIsoAt n A m τ k f a b c ha hb hc T).hom =
        (@tensorIsoAt n A m' τ' k f a b c ha hb hc T).hom := by
    intro k f a b c ha hb hc T
    simp only [tensorIsoAt, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom]
    rw [← Category.assoc, ← hμ, Category.assoc]
    congr 1
    rw [← Category.assoc]
    congr 1
    have := hν ((hoCat.map (A.map f)).obj T)
    exact this ▸ by simp
  -- the comparison of the two units
  obtain ⟨p₀⟩ : Nonempty (hoCat (A.obj (0 : ℕ))) :=
    ⟨(hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj
      (@tensorUnit _ _ m.toMonoidalCategoryStruct)⟩
  let η : @tensorUnit _ _ m'.toMonoidalCategoryStruct ≅
      @tensorUnit _ _ m.toMonoidalCategoryStruct := ε'.app p₀ ≪≫ (ε.app p₀).symm
  have hη : ∀ q : hoCat (A.obj (0 : ℕ)), η.hom ≫ ε.hom.app q = ε'.hom.app q := by
    intro q
    obtain ⟨u⟩ := h₀ p₀ q
    have e₁ := ε.hom.naturality u
    have e₂ := ε'.hom.naturality u
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at e₁ e₂
    simp only [η, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
    rw [e₁, e₂, Iso.inv_hom_id_app_assoc]
  refine @Functor.nonempty_braided_of_tensorator _ _ m s.toBraidedCategory _ _ m'
    s'.toBraidedCategory (𝟭 _) (fun X Y => ν.app (X, Y)) η hμ ?_ ?_ ?_
  · -- associators: every triple of objects is that of an object over `⟨3⟩`
    intro X Y Z
    obtain ⟨T, ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := h₃ X Y Z
    refine @Functor.tensorator_assoc_of_iso _ _ m _ _ m' (𝟭 _) (fun X Y => ν.app (X, Y)) hμ
      _ _ _ _ _ _ eX.symm eY.symm eZ.symm ?_
    refine @Functor.tensorator_assoc_of_comparison _ _ m _ _ m' (𝟭 _) (fun X Y => ν.app (X, Y))
      hμ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (hα T) (hα' T)
    · exact K _ _ _ _ T
    · exact K _ _ _ _ T
    · exact K _ _ _ _ T
    · exact K _ _ _ _ T
  · -- left unitors
    intro X
    refine @Functor.tensorator_leftUnitor_of_comparison _ _ m _ _ m' (𝟭 _)
      (fun X Y => ν.app (X, Y)) η hμ _ _ _ _ _ _ _ _ _ _ ?_ ?_ (hu X) (hu' X)
    · change η.hom ≫ _ ≫ _ = _
      rw [← Category.assoc, hη]
    · exact K _ _ _ _ X
  · -- braidings: every pair of objects is that of an object over `⟨2⟩`
    intro X Y
    let T := P.objPreimage (X, Y)
    let e : P.obj T ≅ (X, Y) := P.objObjPreimageIso (X, Y)
    refine @Functor.tensorator_braiding_of_iso _ _ m s.toBraidedCategory _ _ m'
      s'.toBraidedCategory (𝟭 _) (fun X Y => ν.app (X, Y)) hμ _ _ _ _
      ((CategoryTheory.Prod.fst _ _).mapIso e).symm ((CategoryTheory.Prod.snd _ _).mapIso e).symm
      ?_
    refine @Functor.tensorator_braiding_of_comparison _ _ m s.toBraidedCategory _ _ m'
      s'.toBraidedCategory (𝟭 _) (fun X Y => ν.app (X, Y)) _ _ _ (τ.hom.app T) _ (τ'.hom.app T) _
      ?_ ?_ (hβ T) (hβ' T)
    · change ν.hom.app (P.obj T) ≫ τ.hom.app T = τ'.hom.app T
      rw [hν T, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    · exact K _ _ _ _ T

/-- Being induced is invariant under isomorphism of symmetric monoidal structures. Let a
symmetric monoidal structure on the homotopy category of `A⟨1⟩` be induced by `A`, and let the
identity functor have a braided monoidal structure from it to the structure given by `m'` and
`s'`. Then the second structure is induced by `A`: its comparisons are those of the first
structure preceded by the comparison of the two tensor products and of the two units. -/
theorem InducedComparisons.of_braided_id {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    [m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) (m' : MonoidalCategory (hoCat (A.obj (1 : ℕ))))
    (s' : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ m')
    (F : @Functor.Braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
      (𝟭 (hoCat (A.obj (1 : ℕ))))) :
    Nonempty (@InducedComparisons n A m' s') := by
  obtain ⟨⟨hA, τ, ε, hα, hβ, hu⟩⟩ := h
  let M := @Functor.Braided.toMonoidal _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
    (𝟭 _) F
  let μ : ∀ X Y : hoCat (A.obj (1 : ℕ)), @tensorObj _ _ m'.toMonoidalCategoryStruct X Y ≅
      @tensorObj _ _ m.toMonoidalCategoryStruct X Y := fun X Y =>
    @Functor.Monoidal.μIso _ _ m _ _ m' (𝟭 _) M X Y
  let η : @tensorUnit _ _ m'.toMonoidalCategoryStruct ≅
      @tensorUnit _ _ m.toMonoidalCategoryStruct := @Functor.Monoidal.εIso _ _ m _ _ m' (𝟭 _) M
  have hμ : ∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
      @tensorHom _ _ m'.toMonoidalCategoryStruct _ _ _ _ f g ≫ (μ X' Y').hom =
        (μ X Y).hom ≫ @tensorHom _ _ m.toMonoidalCategoryStruct _ _ _ _ f g := fun f g =>
    @Functor.LaxMonoidal.μ_natural _ _ m _ _ m' (𝟭 _)
      (@Functor.Monoidal.toLaxMonoidal _ _ m _ _ m' (𝟭 _) M) _ _ _ _ f g
  -- the comparisons of the second structure
  let τ' : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙ @tensor _ _ m' ≅
      hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) :=
    NatIso.ofComponents (fun T => μ _ _ ≪≫ τ.app T) (fun {T T'} φ => by
      have e := τ.hom.naturality φ
      simp only [Functor.comp_map, Functor.prod'_map, tensor_map] at e
      simp only [Functor.comp_map, Functor.prod'_map, tensor_map, Iso.trans_hom, Iso.app_hom,
        Category.assoc]
      rw [← e, ← Category.assoc, hμ, Category.assoc])
  let ε' : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj
        (@tensorUnit _ _ m'.toMonoidalCategoryStruct) ≅
      hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) :=
    NatIso.ofComponents (fun p => η ≪≫ ε.app p) (fun {p q} φ => by
      have e := ε.hom.naturality φ
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at e
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Iso.trans_hom,
        Iso.app_hom, Category.assoc, e])
  have K : ∀ {k : SegalGamma} (f : k ⟶ (2 : ℕ)) {a b c : k ⟶ (1 : ℕ)}
      (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
      (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj k)),
      (@tensorIsoAt n A m' τ' k f a b c ha hb hc T).hom =
        (μ ((hoCat.map (A.map a)).obj T) ((hoCat.map (A.map b)).obj T)).hom ≫
          (@tensorIsoAt n A m τ k f a b c ha hb hc T).hom := by
    intro k f a b c ha hb hc T
    simp only [tensorIsoAt, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom, τ',
      NatIso.ofComponents_hom_app, Category.assoc]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hμ _ _))).trans
      (Category.assoc _ _ _)
  refine ⟨@InducedComparisons.mk _ A m' s' hA τ' ε' (fun T => ?_) (fun T => ?_) (fun X => ?_)⟩
  · rw [K, K, K, K]
    exact @Functor.comparison_assoc_of_tensorator _ _ m _ _ m' (𝟭 _) μ hμ _ _ _ _ _ _ _ _ _ _
      (@Functor.LaxMonoidal.associativity _ _ m _ _ m' (𝟭 _)
        (@Functor.Monoidal.toLaxMonoidal _ _ m _ _ m' (𝟭 _) M) _ _ _) (hα T)
  · rw [K]
    exact @Functor.comparison_braiding_of_tensorator _ _ m s.toBraidedCategory _ _ m'
      s'.toBraidedCategory (𝟭 _) μ _ _ _ _ _
      (@Functor.LaxBraided.braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory (𝟭 _)
        (@Functor.Braided.toLaxBraided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
          (𝟭 _) F) _ _) (hβ T)
  · rw [K]
    have key := @Functor.comparison_leftUnitor_of_tensorator _ _ m _ _ m' (𝟭 _) μ η hμ _ _ _ _
      _ _ _ _
      (@Functor.LaxMonoidal.left_unitality _ _ m _ _ m' (𝟭 _)
        (@Functor.Monoidal.toLaxMonoidal _ _ m _ _ m' (𝟭 _) M) X) (hu X)
    refine key.trans ?_
    simp only [ε', NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Category.assoc,
      Functor.id_map]

/-- The induced structures form one isomorphism class. Let `A` satisfy the Segal conditions on
homotopy categories of `InducedComparisons.nonempty_braided_id` and let a symmetric monoidal
structure on the homotopy category of `A⟨1⟩` be induced by `A`. Then another symmetric monoidal
structure, given by `m'` and `s'`, is induced by `A` exactly when the identity functor has a
braided monoidal structure from the first structure to it. -/
theorem InducedComparisons.iff_nonempty_braided_id {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    [m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) (m' : MonoidalCategory (hoCat (A.obj (1 : ℕ))))
    (s' : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ m')
    (h₀ : ∀ p q : hoCat (A.obj (0 : ℕ)), Nonempty (p ⟶ q))
    (h₂ : ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence)
    (h₃ : ∀ X Y Z : hoCat (A.obj (1 : ℕ)), ∃ T : hoCat (A.obj (3 : ℕ)),
      Nonempty ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T ≅ X) ∧
      Nonempty ((hoCat.map (A.map (SegalGamma.segalMorphism 3 1))).obj T ≅ Y) ∧
      Nonempty ((hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T ≅ Z)) :
    Nonempty (@InducedComparisons n A m' s') ↔
      Nonempty (@Functor.Braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
        (𝟭 (hoCat (A.obj (1 : ℕ))))) :=
  ⟨fun h' => @InducedComparisons.nonempty_braided_id n A m s h m' s' h' h₀ h₂ h₃,
    fun ⟨F⟩ => @InducedComparisons.of_braided_id n A m s h m' s' F⟩

/-- The Γ-object of the lines is of the source's kind, a symmetric monoidal Segal space, and it
satisfies the Segal conditions on homotopy categories under which the induced structure is
determined: the homotopy category of its value at `⟨0⟩` has one object, the two Segal morphisms
give an equivalence from the homotopy category of its value at `⟨2⟩` to the pairs of lines, and
every triple of lines is the triple of images of an object over `⟨3⟩`. -/
theorem lineGamma_segal_hoCat :
    IsSymmetricMonoidal lineGamma ∧
      (∀ p q : hoCat (lineGamma.obj (0 : ℕ)), Nonempty (p ⟶ q)) ∧
      ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence ∧
      ∀ X Y Z : hoCat (lineGamma.obj (1 : ℕ)), ∃ T : hoCat (lineGamma.obj (3 : ℕ)),
        Nonempty ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 3 0))).obj T ≅ X) ∧
        Nonempty ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 3 1))).obj T ≅ Y) ∧
        Nonempty ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 3 2))).obj T ≅ Z) :=
  ⟨isSymmetricMonoidal_lineGamma, lineGamma_nonempty_hom_zero,
    lineGamma_segal_two_isEquivalence, lineGamma_segal_three⟩

/-- Existence and uniqueness on the source's kind of example. The Γ-object of a commutative
monoid `M` is a symmetric monoidal Segal space, the homotopy category of its value at `⟨1⟩` has
a symmetric monoidal structure induced by it, and another symmetric monoidal structure, given
by `m'` and `s'`, is induced exactly when the identity functor has a braided monoidal structure
from the first structure to it: the induced structures form one isomorphism class. -/
theorem exists_inducedComparisons_gammaOne_unique (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidal (gammaOne M) ∧
      ∃ (m : MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ))))
        (s : @SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ))) _ m),
        Nonempty (@InducedComparisons 0 (gammaOne M) m s) ∧
          ∀ (m' : MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ))))
            (s' : @SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ))) _ m'),
            Nonempty (@InducedComparisons 0 (gammaOne M) m' s') ↔
              Nonempty (@Functor.Braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
                (𝟭 (hoCat ((gammaOne M).obj (1 : ℕ))))) := by
  obtain ⟨-, -, m, s, -, h⟩ := exists_inducedComparisons_gammaOne M
  obtain ⟨h₀, h₂, h₃⟩ := gammaOne_segal_hoCat M
  exact ⟨isSymmetricMonoidal_gammaOne M, m, s, h, fun m' s' =>
    @InducedComparisons.iff_nonempty_braided_id 0 (gammaOne M) m s h m' s' h₀ h₂ h₃⟩

/-- Existence and uniqueness on an example with automorphisms. The Γ-object of the lines is a
symmetric monoidal Segal space, the homotopy category of the lines has a symmetric monoidal
structure induced by it, and another symmetric monoidal structure, given by `m'` and `s'`, is
induced exactly when the identity functor has a braided monoidal structure from the first
structure to it. Here the homotopy category is not determined by its objects, so the comparison
of two induced structures has to respect the associators, the unitors and the symmetries as
morphisms. -/
theorem exists_inducedComparisons_lineGamma_unique :
    IsSymmetricMonoidal lineGamma ∧
      ∃ (m : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ))))
        (s : @SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) _ m),
        Nonempty (@InducedComparisons 0 lineGamma m s) ∧
          ∀ (m' : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ))))
            (s' : @SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) _ m'),
            Nonempty (@InducedComparisons 0 lineGamma m' s') ↔
              Nonempty (@Functor.Braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
                (𝟭 (hoCat (lineGamma.obj (1 : ℕ))))) :=
  ⟨isSymmetricMonoidal_lineGamma, lineMonoidal, lineSymmetric, inducedComparisons_lineSymmetric,
    fun m' s' => @InducedComparisons.iff_nonempty_braided_id 0 lineGamma lineMonoidal
      lineSymmetric inducedComparisons_lineSymmetric m' s' lineGamma_nonempty_hom_zero
      lineGamma_segal_two_isEquivalence lineGamma_segal_three⟩

/-- The induced structures on an example with automorphisms. A symmetric monoidal structure on
the homotopy category of the lines is induced by the Γ-object of the lines exactly when the
identity functor has a braided monoidal structure from the structure of the commutative monoid
of the lines to it: the induced structures are the structures isomorphic to that one. -/
theorem inducedComparisons_lineGamma_iff [m : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ)))] :
    Nonempty (InducedComparisons lineGamma) ↔
      Nonempty (@Functor.Braided _ _ lineMonoidal lineSymmetric.toBraidedCategory _ _ m
        s.toBraidedCategory (𝟭 (hoCat (lineGamma.obj (1 : ℕ))))) :=
  @InducedComparisons.iff_nonempty_braided_id 0 lineGamma lineMonoidal lineSymmetric
    inducedComparisons_lineSymmetric m s lineGamma_nonempty_hom_zero
    lineGamma_segal_two_isEquivalence lineGamma_segal_three

/-- The even line, the unit of the structure of the commutative monoid of the lines. -/
abbrev evenLine : hoCat (lineGamma.obj (1 : ℕ)) :=
  lineObj fun _ => (0, 0)

/-- An induced structure whose constraints are not transport isomorphisms. The homotopy
category of the lines has a symmetric monoidal structure induced by the Γ-object of the lines
in which the associativity constraint of three odd lines, the left unit constraint of the odd
line and the symmetry of the even line with the odd line are not transport isomorphisms: they
have sign `1`. So the conditions on the associators and on the left unitors hold here with
comparisons `τ` that are not transport isomorphisms either, and being induced forces the
symmetry only at the objects fixed by the exchange. -/
theorem exists_inducedComparisons_lineGamma_twisted :
    ∃ (m : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ))))
      (s : @SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) _ m),
      Nonempty (@InducedComparisons 0 lineGamma m s) ∧
        (∀ h, (@MonoidalCategoryStruct.associator _ _ m.toMonoidalCategoryStruct oddLine oddLine
          oddLine).hom ≠ eqToHom h) ∧
        (∀ h, (@MonoidalCategoryStruct.leftUnitor _ _ m.toMonoidalCategoryStruct oddLine).hom ≠
          eqToHom h) ∧
        ∀ h, (@BraidedCategory.braiding _ _ m s.toBraidedCategory evenLine oddLine).hom ≠
          eqToHom h := by
  obtain ⟨F⟩ := nonempty_braided_id_lineTwisted
  have d₁ : lineDeg oddLine = 1 := rfl
  have d₀ : lineDeg evenLine = 0 := rfl
  refine ⟨lineTwistedMonoidal, lineTwistedSymmetric,
    @InducedComparisons.of_braided_id 0 lineGamma lineMonoidal lineSymmetric
      inducedComparisons_lineSymmetric lineTwistedMonoidal lineTwistedSymmetric F,
    fun h e => ?_, fun h e => ?_, fun h e => ?_⟩
  · have key := congrArg (lineSgn 0) e
    rw [lineSgn_twisted_associator_hom, lineSgn_eqToHom, d₁] at key
    exact absurd key (by decide)
  · have key := congrArg (lineSgn 0) e
    rw [lineSgn_twisted_leftUnitor_hom, lineSgn_eqToHom, d₁] at key
    exact absurd key (by decide)
  · have key := congrArg (lineSgn 0) e
    rw [lineSgn_twisted_braiding_hom, lineSgn_eqToHom, d₀, d₁] at key
    exact absurd key (by decide)

section Normalised

attribute [local instance] lineMonoidal lineSymmetric

/-- The condition over `⟨3⟩` normalises the comparison with the span.  For all comparisons that
exhibit the structure of the monoid of lines as induced, the comparison at the even and the odd
line has the sign of the comparison at two even lines: the instance of the associativity for the
lines even, even, odd. -/
theorem InducedComparisons.lineSgn_tensorIso_even_odd (h : InducedComparisons lineGamma) :
    lineSgn 0 (h.tensorIso.hom.app (lineObj ![(0, 0), (1, 0)])) =
      lineSgn 0 (h.tensorIso.hom.app (lineObj ![(0, 0), (0, 0)])) := by
  let T : hoCat (lineGamma.obj (3 : ℕ)) := lineObj ![(0, 0), (0, 0), (1, 0)]
  have key := congrArg (lineSgn 0) (h.associator_eq T)
  simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, eqToIso.hom,
    eqToIso.inv, tensorIso_hom, lineSgn_comp, lineSgn_tensorHom, lineSgn_whiskerLeft,
    lineSgn_whiskerRight, lineSgn_associator_hom, lineSgn_eqToHom, zero_add, add_zero] at key
  have at_eq : ∀ {S : hoCat (lineGamma.obj (2 : ℕ))} {t : Fin 2 → ZMod 2 × signCocycles 0},
      lineEl S = t → lineSgn 0 (h.tensorIso.hom.app S) =
        lineSgn 0 (h.tensorIso.hom.app (lineObj t)) := by
    rintro S _ rfl
    rfl
  rw [at_eq (S := (hoCat.map (lineGamma.map (SegalGamma.ofFun ![0, 1, 2]))).obj T)
      (t := ![(0, 0), (1, 0)]) (funext fun j => by fin_cases j <;> rfl),
    at_eq (S := (hoCat.map (lineGamma.map (SegalGamma.ofFun ![1, 2, 2]))).obj T)
      (t := ![(0, 0), (1, 0)]) (funext fun j => by fin_cases j <;> rfl),
    at_eq (S := (hoCat.map (lineGamma.map (SegalGamma.ofFun ![1, 2, 0]))).obj T)
      (t := ![(0, 0), (0, 0)]) (funext fun j => by fin_cases j <;> rfl),
    at_eq (S := (hoCat.map (lineGamma.map (SegalGamma.ofFun ![1, 1, 2]))).obj T)
      (t := ![(0, 0), (1, 0)]) (funext fun j => by fin_cases j <;> rfl)] at key
  exact add_right_cancel key

/-- The condition on the left unitor fixes the comparison of the units.  For all comparisons that
exhibit the structure of the monoid of lines as induced, the sign of the comparison of the units
is that of the comparison with the span at the even and the odd line. -/
theorem InducedComparisons.lineSgn_unitIso (h : InducedComparisons lineGamma)
    (T : hoCat (lineGamma.obj (0 : ℕ))) :
    lineSgn 0 (h.unitIso.hom.app T) =
      lineSgn 0 (h.tensorIso.hom.app (lineObj ![(0, 0), (1, 0)])) := by
  have key := congrArg (lineSgn 0) (h.leftUnitor_eq oddLine)
  simp only [tensorIsoAt, hoGammaCompIso, hoGammaIdIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    eqToIso.hom, eqToIso.inv, tensorIso_hom, lineSgn_comp, lineSgn_tensorHom,
    lineSgn_leftUnitor_hom, lineSgn_eqToHom, zero_add, add_zero] at key
  have at_eq : ∀ {S : hoCat (lineGamma.obj (2 : ℕ))} {t : Fin 2 → ZMod 2 × signCocycles 0},
      lineEl S = t → lineSgn 0 (h.tensorIso.hom.app S) =
        lineSgn 0 (h.tensorIso.hom.app (lineObj t)) := by
    rintro S _ rfl
    rfl
  have at_zero : ∀ S : hoCat (lineGamma.obj (0 : ℕ)),
      lineSgn 0 (h.unitIso.hom.app S) = lineSgn 0 (h.unitIso.hom.app T) := fun S => by
    obtain rfl : S = T := congrArg lineObj (funext fun i : Fin 0 => i.elim0 :
      lineEl S = lineEl T)
    rfl
  rw [at_zero, at_eq (S := (hoCat.map (lineGamma.map (SegalGamma.ofFun ![2]))).obj oddLine)
      (t := ![(0, 0), (1, 0)]) (funext fun j => by fin_cases j <;> rfl)] at key
  exact CharTwo.add_eq_zero.1 key.symm

end Normalised

open LinePairs in
/-- The condition over `⟨3⟩` is a condition on the comparison with the span.  The homotopy category
of the pairs of lines has four objects.  Two families of comparisons that exhibit the same symmetric
monoidal structure on it as induced differ, at every pair `S` of its objects, by a sign `d S`.  At
the objects `X`, `Y`, `Z` over which an object `T` over `⟨3⟩` lies, these signs satisfy
`d (Y, Z) + d (X, Y ⊗ Z) = d (X, Y) + d (X ⊗ Y, Z)`. -/
theorem InducedComparisons.pairSgn_sub_cocycle
    [MonoidalCategory (hoCat (linePairs.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (linePairs.obj (1 : ℕ)))] (h h' : InducedComparisons linePairs)
    (i : Fin 2) (T : hoCat (linePairs.obj (3 : ℕ))) :
    let d : hoCat (linePairs.obj (2 : ℕ)) → ZMod 2 := fun S =>
      pairSgn i (h.tensorIso.hom.app S) - pairSgn i (h'.tensorIso.hom.app S)
    d ((hoCat.map (linePairs.map (SegalGamma.ofFun ![0, 1, 2]))).obj T) +
        d ((hoCat.map (linePairs.map (SegalGamma.ofFun ![1, 2, 2]))).obj T) =
      d ((hoCat.map (linePairs.map (SegalGamma.ofFun ![1, 2, 0]))).obj T) +
        d ((hoCat.map (linePairs.map (SegalGamma.ofFun ![1, 1, 2]))).obj T) := by
  have key := congrArg (pairSgn i) (h.associator_eq T)
  have key' := congrArg (pairSgn i) (h'.associator_eq T)
  simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, eqToIso.hom,
    eqToIso.inv, tensorIso_hom, pairSgn_comp, pairSgn_tensorHom h.tensorIso, ← id_tensorHom,
    ← tensorHom_id, pairSgn_id, pairSgn_eqToHom, zero_add, add_zero] at key key'
  intro d
  linear_combination key - key'

/-! ### The right unitor -/

/-- The right unitor of an induced structure is the one induced by `A`, although the
definition constrains only the left unitor. For every induced structure there are comparisons
`τ` and `ε` that express the left unitor of every object `X` as in the definition and also its
right unitor: the right unitor of `X` is `X` tensored with `ε` at the image of `X` over `⟨0⟩`,
followed by the comparison along the inclusion of `⟨1⟩` into `⟨2⟩` as the first element. This
follows from the conditions on the left unitors and on the braidings, since the exchange of the
two elements of `⟨2⟩` exchanges the two inclusions of `⟨1⟩`. -/
theorem InducedComparisons.exists_rightUnitor_hom {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) :
    ∃ (τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙
        tensor (hoCat (A.obj (1 : ℕ))) ≅ hoCat.map (A.map (SegalGamma.ofFun ![1, 1])))
      (ε : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) ≅
        hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))),
      (∀ X : hoCat (A.obj (1 : ℕ)),
        (λ_ X).hom =
          ((ε.hom.app ((hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj X) ≫
                (hoGammaCompIso A (SegalGamma.ofFun (m' := 0) ![0]) (SegalGamma.unitHom (1 : ℕ))
                  rfl X).inv) ⊗ₘ (hoGammaIdIso A X).inv) ≫
            (tensorIsoAt A τ (SegalGamma.ofFun ![2])
              (a := SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _)
              (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
              (SegalGamma.hom_ext (by decide)) X).hom ≫
            (hoGammaIdIso A X).hom) ∧
      ∀ X : hoCat (A.obj (1 : ℕ)),
        (ρ_ X).hom =
          ((hoGammaIdIso A X).inv ⊗ₘ
              (ε.hom.app ((hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj X) ≫
                (hoGammaCompIso A (SegalGamma.ofFun (m' := 0) ![0]) (SegalGamma.unitHom (1 : ℕ))
                  rfl X).inv)) ≫
            (tensorIsoAt A τ (SegalGamma.ofFun ![1]) (a := 𝟙 _)
              (b := SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ))
              (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
              (SegalGamma.hom_ext (by decide)) X).hom ≫
            (hoGammaIdIso A X).hom := by
  obtain ⟨⟨-, τ, ε, -, hβ, hu⟩⟩ := h
  refine ⟨τ, ε, hu, fun X => ?_⟩
  -- the braiding exchanges the comparisons along the two inclusions of `⟨1⟩` into `⟨2⟩`
  have aux : ∀ (T S : hoCat (A.obj (2 : ℕ)))
      (_ : (hoCat.map (A.map (SegalGamma.ofFun ![2, 1]))).obj T = S)
      (U V W : hoCat (A.obj (1 : ℕ)))
      (e₁ : U = (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
      (e₂ : V = (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)
      (e₃ : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj T = W)
      (e₁' : V = (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj S)
      (e₂' : U = (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj S)
      (e₃' : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj S = W),
      (β_ U V).hom ≫ (eqToHom e₁' ⊗ₘ eqToHom e₂') ≫ τ.hom.app S ≫ eqToHom e₃' =
        (eqToHom e₁ ⊗ₘ eqToHom e₂) ≫ τ.hom.app T ≫ eqToHom e₃ := by
    intro T S hS U V W e₁ e₂ e₃
    subst hS
    subst e₁
    subst e₂
    subst e₃
    intro e₁' e₂' e₃'
    have key := hβ T
    simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom,
      Iso.symm_hom, eqToIso.hom, eqToIso.inv] at key
    rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id, tensorHom_id,
      id_whiskerRight, Category.id_comp]
    exact key
  have hf : SegalGamma.ofFun (m := 1) (m' := 2) ![1] ≫ SegalGamma.ofFun (m' := 2) ![2, 1] =
      SegalGamma.ofFun (m := 1) (m' := 2) ![2] := SegalGamma.hom_ext (by decide)
  rw [← braiding_leftUnitor, hu X, ← Category.assoc, ← BraidedCategory.braiding_naturality,
    Category.assoc]
  congr 1
  rw [← Category.assoc]
  congr 1
  simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom,
    Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  exact aux ((hoCat.map (A.map (SegalGamma.ofFun ![1]))).obj X)
    ((hoCat.map (A.map (SegalGamma.ofFun ![2]))).obj X)
    (by rw [← hf, A.map_comp]; rfl) _ _ _ _ _ _ _ _ _

/-! ### The structure of a symmetric monoidal Segal space -/

/-- For a symmetric monoidal Segal space the two Segal morphisms of `⟨2⟩` give an equivalence of
homotopy categories, and the tensor product of the structure is its inverse followed by the fold:
the map that the source obtains from the span. -/
theorem hoSymmMonoidal_tensor_iso_inverse_fold
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)} (hA : IsSymmetricMonoidal A) :
    ∃ _ : ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence,
      Nonempty (@tensor (hoCat (A.obj (1 : ℕ))) _ (hoSymmMonoidal hA).1 ≅
        ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
            (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))).asEquivalence.inverse ⋙
          hoCat.map (A.map SegalGamma.fold)) := by
  have hE := Bridge.isEquivalence_segalPair hA
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let := (hoSymmMonoidal hA).1
  let := (hoSymmMonoidal hA).2
  obtain ⟨c⟩ := hoSymmMonoidal_nonempty_comparisons hA
  refine ⟨hE, ⟨((Functor.whiskeringLeft _ _ _).obj P).preimageIso (c.tensorIso ≪≫ ?_)⟩⟩
  exact eqToIso (by rw [SegalGamma.ofFun_one_one]) ≪≫
    (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight P.asEquivalence.unitIso _ ≪≫ Functor.associator _ _ _

/-- The structure does not depend on the choices made: a symmetric monoidal structure is read
off a symmetric monoidal Segal space exactly when the identity functor has a braided monoidal
structure from the chosen one to it. -/
theorem hoSymmMonoidal_unique {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) (m' : MonoidalCategory (hoCat (A.obj (1 : ℕ))))
    (s' : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ m') :
    Nonempty (@InducedComparisons 0 A m' s') ↔
      Nonempty (@Functor.Braided _ _ (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2.toBraidedCategory
        _ _ m' s'.toBraidedCategory (𝟭 (hoCat (A.obj (1 : ℕ))))) :=
  @InducedComparisons.iff_nonempty_braided_id 0 A (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2
    (hoSymmMonoidal_nonempty_comparisons hA) m' s' hA.nonempty_hoCat_zero_hom
    (Bridge.isEquivalence_segalPair hA) fun X Y Z => by
      have := hA.isEquivalence_hoSegalFunctor 3
      obtain ⟨T, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := hoSegalFunctor A 3) ![X, Y, Z]
      exact ⟨T, ⟨Pi.isoApp e 0⟩, ⟨Pi.isoApp e 1⟩, ⟨Pi.isoApp e 2⟩⟩

/-- A map of symmetric monoidal Segal spaces gives a braided monoidal functor between the
homotopy categories with their structures. -/
theorem hoSymmMonoidal_braided_map {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) (hA' : IsSymmetricMonoidal A') (Z : A ⟶ A') :
    Nonempty (@Functor.Braided _ _ (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2.toBraidedCategory
      _ _ (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2.toBraidedCategory
      (hoCat.map (Z.app (1 : ℕ)))) :=
  @InducedComparisons.nonempty_braided_map A A' (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2
    (hoSymmMonoidal_nonempty_comparisons hA) hA (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2
    (hoSymmMonoidal_nonempty_comparisons hA') Z

/-- The values on the Segal space of a commutative monoid `M`: the tensor product of `a` and `b`
is `a + b` and the unit is `0`. -/
theorem hoSymmMonoidal_gammaOne (M : Type u) [AddCommMonoid M] :
    (∀ a b : M,
      @tensorObj _ _ (hoSymmMonoidal (isSymmetricMonoidal_gammaOne M)).1.toMonoidalCategoryStruct
          (hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => a)
          (hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => b) =
        hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => a + b) ∧
      @tensorUnit _ _
          (hoSymmMonoidal (isSymmetricMonoidal_gammaOne M)).1.toMonoidalCategoryStruct =
        hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => 0 :=
  (@inducedComparisons_gammaOne_iff M _ (hoSymmMonoidal (isSymmetricMonoidal_gammaOne M)).1
    (hoSymmMonoidal (isSymmetricMonoidal_gammaOne M)).2).1
    (hoSymmMonoidal_nonempty_comparisons _)

/-- On the natural numbers under addition the structure is not the one given by the maximum. -/
theorem hoSymmMonoidal_gammaOne_ne_max :
    @tensorObj _ _ (hoSymmMonoidal (isSymmetricMonoidal_gammaOne ℕ)).1.toMonoidalCategoryStruct
        (hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) fun _ => (1 : ℕ))
        (hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) fun _ => (1 : ℕ)) ≠
      hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) fun _ => (max 1 1 : ℕ) := by
  rw [(hoSymmMonoidal_gammaOne ℕ).1]
  intro h
  exact absurd (congrFun (hoCat.mk_bijective.1 h) 0) (by decide)

/-- On the lines the structure is that of the commutative monoid of lines, and the symmetry of
the odd line with itself is the identity, not the sign of the Koszul rule. -/
theorem hoSymmMonoidal_lineGamma :
    Nonempty (@Functor.Braided _ _ lineMonoidal lineSymmetric.toBraidedCategory _ _
      (hoSymmMonoidal isSymmetricMonoidal_lineGamma).1
      (hoSymmMonoidal isSymmetricMonoidal_lineGamma).2.toBraidedCategory
      (𝟭 (hoCat (lineGamma.obj (1 : ℕ))))) ∧
    (@BraidedCategory.braiding _ _ (hoSymmMonoidal isSymmetricMonoidal_lineGamma).1
      (hoSymmMonoidal isSymmetricMonoidal_lineGamma).2.toBraidedCategory oddLine oddLine).hom =
        𝟙 _ :=
  ⟨(@inducedComparisons_lineGamma_iff (hoSymmMonoidal isSymmetricMonoidal_lineGamma).1
      (hoSymmMonoidal isSymmetricMonoidal_lineGamma).2).1 (hoSymmMonoidal_nonempty_comparisons _),
    @InducedComparisons.braiding_oddLine (hoSymmMonoidal isSymmetricMonoidal_lineGamma).1
      (hoSymmMonoidal isSymmetricMonoidal_lineGamma).2 (hoSymmMonoidal_nonempty_comparisons _)⟩

/-! ### Segal maps that are only Dwyer–Kan equivalences -/

section DwyerKan

open Limits in
/-- The powers of a Dwyer–Kan equivalence are Dwyer–Kan equivalences. -/
theorem isDwyerKanEquivalence_powerMap {n : ℕ} {P Q : NUpleSimplicialSpace.{u} n} {f : P ⟶ Q}
    (hf : IsDwyerKanEquivalence f) :
    ∀ m : ℕ, IsDwyerKanEquivalence (Limits.Pi.map fun _ : Fin m => f)
  | 0 => by
    have e : (Limits.Pi.map fun _ : Fin 0 => f) =
        ((HigherFusion.powerZero P).symm ≪≫ HigherFusion.powerZero Q).hom :=
      Pi.hom_ext _ _ fun i => i.elim0
    rw [e]
    exact isDwyerKanEquivalence_of_isIso _
  | m + 1 => by
    have e : (Limits.Pi.map fun _ : Fin (m + 1) => f) =
        (HigherFusion.powerSplit P m).hom ≫ (f ⊗ₘ Limits.Pi.map fun _ : Fin m => f) ≫
          (HigherFusion.powerSplit Q m).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      ext : 1
      · simp [HigherFusion.powerSplit]
      · refine Pi.hom_ext _ _ fun i => ?_
        simp [HigherFusion.powerSplit]
    rw [e]
    exact ((hf.tensorHom (isDwyerKanEquivalence_powerMap hf m)).comp_isIso _).isIso_comp _

open Limits in
/-- The completion of a functor from `Γ` to n-fold Segal spaces whose Segal maps are only Dwyer–Kan
equivalences is a symmetric monoidal complete n-fold Segal space. -/
theorem isSymmetricMonoidalComplete_of_isCompletion {n : ℕ}
    {A K : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : IsSymmetricMonoidalSegal A) (i : A ⟶ K)
    (hi : ∀ m, IsCompletion (i.app m)) : IsSymmetricMonoidalComplete K := by
  refine ⟨⟨fun m => (hi m).2.1.1, fun m k => ?_⟩, fun m => (hi m).2.1⟩
  have hp := HigherFusion.isNFoldSegal_power _ (hi (1 : ℕ)).2.1.1 m
  have hP : IsCompleteNFoldSegal (∏ᶜ fun _ : Fin m => K.obj (1 : ℕ)) := by
    refine ⟨hp, fun k => ?_, fun j => HigherFusion.satisfiesCSS_power _ ((hi (1 : ℕ)).2.1.2.2 j) m⟩
    exact kanComplex_pi_obj _ (fun _ k => (hi (1 : ℕ)).2.1.2.1 k.unop) (op k)
  have e : i.app (m : ℕ) ≫ (Pi.lift fun β : Fin m => K.map (SegalGamma.segalMorphism m β)) =
      (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β)) ≫
        Limits.Pi.map fun _ : Fin m => i.app (1 : ℕ) := by
    refine Pi.hom_ext _ _ fun β => ?_
    simp
  have h := (hA.2 m).comp_of_isNFoldSegal (isDwyerKanEquivalence_powerMap (hi (1 : ℕ)).2.2 m) hp
  rw [← e] at h
  exact (isWeakEquivalence_pi_lift_app_iff _ _ k).1
    (((hi m).2.2.of_comp_left_of_isCompleteNFoldSegal h (hA.1 m) (hi m).2.1
      hP).isWeakEquivalence_app_of_isCompleteNFoldSegal (hi m).2.1 hP k)

/-- If the Segal maps of a functor `A` from `Γ` to Segal spaces are only Dwyer–Kan equivalences, the
structure is that of its completion `K`, which has the same homotopy category and induces one. -/
theorem exists_inducedComparisons_of_isCompletion
    {A K : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)} (hA : IsSymmetricMonoidalSegal A)
    (i : A ⟶ K) (hi : ∀ m, IsCompletion (i.app m)) :
    (hoCat.map (i.app (1 : ℕ))).IsEquivalence ∧
      ∃ S : (m : MonoidalCategory (hoCat (K.obj (1 : ℕ)))) ×
          @SymmetricCategory (hoCat (K.obj (1 : ℕ))) _ m,
        Nonempty (@InducedComparisons 0 K S.1 S.2) :=
  ⟨HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence (hA.1 _).isSegalSpace_zeroSlice
      (hi (1 : ℕ)).2.1.1.isSegalSpace_zeroSlice _ (hi (1 : ℕ)).2.2,
    exists_inducedComparisons (isSymmetricMonoidalComplete_of_isCompletion hA i hi).1⟩

/-- The constant `Γ`-object on the nerve of the category with two objects and exactly one arrow
between any two of them. -/
abbrev codiscreteBoolGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  (Functor.const SegalGamma).obj (discreteSpace.obj (nerve (Codiscrete Bool)))

open SymmetricMonoidalSegalSanity in
/-- The Segal maps of this `Γ`-object are Dwyer–Kan equivalences, but not levelwise weak
equivalences, so that no structure has `InducedComparisons`. But there is a symmetric monoidal
structure with the same comparisons, and the identity is a braided monoidal functor from it to every
other one. -/
theorem exists_comparisons_codiscrete_bool :
    (∀ (m : MonoidalCategory (hoCat (codiscreteBoolGamma.obj (1 : ℕ))))
        (s : @SymmetricCategory (hoCat (codiscreteBoolGamma.obj (1 : ℕ))) _ m),
      IsEmpty (@InducedComparisons 0 codiscreteBoolGamma m s)) ∧
    ∃ (m : MonoidalCategory (hoCat (codiscreteBoolGamma.obj (1 : ℕ))))
        (s : @SymmetricCategory (hoCat (codiscreteBoolGamma.obj (1 : ℕ))) _ m),
      Nonempty (@FurtherNotions.HoTensorStructure 0 codiscreteBoolGamma _ _ m s (𝟭 _)) ∧
      ∀ (m' : MonoidalCategory (hoCat (codiscreteBoolGamma.obj (1 : ℕ))))
        (s' : @SymmetricCategory (hoCat (codiscreteBoolGamma.obj (1 : ℕ))) _ m'),
      Nonempty (@FurtherNotions.HoTensorStructure 0 codiscreteBoolGamma _ _ m' s' (𝟭 _)) →
        Nonempty (@Functor.Braided _ _ m s.toBraidedCategory _ _ m' s'.toBraidedCategory
          (𝟭 (hoCat (codiscreteBoolGamma.obj (1 : ℕ))))) := by
  obtain ⟨hA, hA'⟩ := isSymmetricMonoidalSegal_and_not_isSymmetricMonoidal_const_discreteSpace
  exact ⟨fun m s => ⟨fun c => hA' c.isSymmetricMonoidal⟩, _, _, hA.nonempty_tensorStructure_id,
    fun m' s' ⟨S⟩ => @IsSymmetricMonoidalSegal.nonempty_braided_id _ _ hA m' s' S⟩

end DwyerKan

end HigherCat
