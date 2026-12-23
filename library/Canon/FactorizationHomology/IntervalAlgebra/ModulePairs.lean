/-
The locally constant algebras on an interval that algebras over AssocRL give.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL
import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.InfinityCat.OperadAlgebra

/-!
# The algebra on an interval given by an algebra over `AssocRL`

Let `V` be a symmetric monoidal ∞-category.  An algebra over the ∞-operad `AssocRL` with values in
`V` is an associative algebra with a unital module at each side.  It gives a locally constant
algebra on `[-1, 1]`: the value on an open interval is the associative algebra, the values on the
half-open intervals at the two ends are the modules, and an inclusion of disjoint intervals in one
interval is sent to the product of the factors in their order along `[-1, 1]`.

## Main definition

* `ComparisonTheorems.IntervalAlgebra.IsAlgebraOf J q S T`: the map `T` is the locally constant algebra on
  the interval `J` that the algebra `S` over `AssocRL` gives.

Its ingredients carry the name `IntervalFam`:

* `ComparisonTheorems.IntervalAlgebra.IntervalFam J`: the category of finite families of basic intervals
  of `J`, whose morphisms record the order along `J`.
* `ComparisonTheorems.IntervalAlgebra.IntervalFam.toOperators J`: its functor to the category of operators
  of `AssocRL`, which forgets the intervals.
* `ComparisonTheorems.IntervalAlgebra.IntervalFam.discs J`: its map to the families of disc-like open
  subsets of `J`, which forgets the order.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology

namespace ComparisonTheorems.IntervalAlgebra

variable {V : SSet.{u + 1}}

/-- A finite family of basic intervals of `J`: a natural number `n` together with basic intervals
`I 0, …, I (n - 1)` of `J`. -/
def IntervalFam (J : Set ℝ) : Type (u + 1) :=
  ULift.{u + 1} (Σ n : ℕ, Fin n → {I : Set ℝ // IntervalOp.IsBasic J I})

namespace IntervalFam

variable {J : Set ℝ}

/-- The number of members of a family. -/
abbrev card (X : IntervalFam.{u} J) : ℕ :=
  X.down.1

/-- The member of index `i` of a family, a set of real numbers. -/
abbrev mem (X : IntervalFam.{u} J) (i : Fin X.card) : Set ℝ :=
  (X.down.2 i).1

open Classical in
/-- The colour of a basic interval `I` of `J`: `L` if `I` contains the least element of `J`, `R` if
it contains the greatest element of `J`, and `M` otherwise. -/
noncomputable def colour (J I : Set ℝ) : AssocRL.Colour :=
  if ∃ x ∈ I, IsLeast J x then .L else if ∃ x ∈ I, IsGreatest J x then .R else .M

/-- The colours of the members of a family, an object of the category of operators of `AssocRL`. -/
noncomputable abbrev colours (X : IntervalFam.{u} J) : AssocRL.Operators.{u + 1} :=
  .of fun i => colour J (X.mem i)

/-- A morphism of families of basic intervals: a morphism between their colours, in the category of
operators of `AssocRL`, under which every interval lies in the one to which it is sent, and the
intervals that are sent to the same one lie along `J` in the linear order of the morphism. -/
def Hom (X Y : IntervalFam.{u} J) : Type :=
  {f : X.colours ⟶ Y.colours // (∀ i j, f.map i = some j → X.mem i ⊆ Y.mem j) ∧
    ∀ j, (f.fibre j).Pairwise fun i i' => ∀ x ∈ X.mem i, ∀ x' ∈ X.mem i', x < x'}

/-- The category of finite families of basic intervals of `J`. -/
noncomputable instance category : Category.{0} (IntervalFam.{u} J) where
  Hom := Hom
  id X := ⟨𝟙 X.colours, fun i j h => (Option.some_inj.1 h : i = j) ▸ subset_rfl,
    fun _ => List.pairwise_singleton _ _⟩
  comp f g := ⟨f.1 ≫ g.1, fun i k h => by
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 h
      exact (f.2.1 i j hj).trans (g.2.1 j k hk),
    fun k => List.pairwise_flatMap.2 ⟨fun j _ => f.2.2 j, (g.2.2 k).imp
      fun h i hi i' hi' x hx x' hx' => h x (f.2.1 i _ (f.1.mem_fibre.1 hi) hx) x'
        (f.2.1 i' _ (f.1.mem_fibre.1 hi') hx')⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Two intervals that a morphism sends to the same one are disjoint. -/
theorem disjoint {X Y : IntervalFam.{u} J} (f : X ⟶ Y) (i i' : Fin X.card) (j : Fin Y.card)
    (hi : f.1.map i = some j) (hi' : f.1.map i' = some j) (hne : i ≠ i') :
    Disjoint (X.mem i) (X.mem i') := by
  have : Std.Symm fun i i' => Disjoint (X.mem i) (X.mem i') := ⟨fun _ _ h => h.symm⟩
  have h : (f.1.fibre j).Pairwise fun i i' => Disjoint (X.mem i) (X.mem i') :=
    (f.2.2 j).imp fun h => Set.disjoint_left.2 fun x hx hx' => (h x hx x hx').false
  exact h.forall (f.1.mem_fibre.2 hi) (f.1.mem_fibre.2 hi') hne

/-- The functor from families of basic intervals to the category of operators of `AssocRL` that
forgets the intervals and keeps their colours and their order along `J`. -/
noncomputable def toOperators (J : Set ℝ) : IntervalFam.{u} J ⥤ AssocRL.Operators.{u + 1} where
  obj X := X.colours
  map f := f.1

/-- The functor from families of basic intervals to families of disc-like open subsets that forgets
the order along `J`. -/
noncomputable def toFam (J : Set ℝ) : IntervalFam.{u} J ⥤ IntervalOp.Fam.{u} J where
  obj X := .of fun i => ⟨X.mem i, (X.down.2 i).2.isDiscLike⟩
  map f := IntervalOp.Fam.homMk f.1.map ⟨disjoint f, f.2.1⟩

/-- The map from the nerve of families of basic intervals to the simplicial set of families of
disc-like open subsets given by the functor that forgets the order. -/
noncomputable def discs (J : Set ℝ) : nerve (IntervalFam.{u} J) ⟶ (IntervalOp.{u} J).1 where
  app _ := ↾fun X => ((toFam J).mapComposableArrows _).obj X

end IntervalFam

/-- The map `T`, from the simplicial set of finite families of disc-like open subsets of the
interval `J` to the symmetric monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`, is *the
locally constant algebra on `J` that `S` gives*, for a map `S` from `AssocRL` to `V`:

* `S` is an algebra over `AssocRL`, a map of ∞-operads;
* `T` is a locally constant algebra on `J`: it lies over `N(Fin_*)` and carries coCartesian edges to
  coCartesian edges and isotopy equivalences to equivalences;
* on the finite families of basic intervals of `J`, `T` is naturally equivalent, over `N(Fin_*)`, to
  the composite of `S` with the functor that sends an interval to its colour and an inclusion of
  disjoint intervals in one interval to the multimorphism given by their linear order along `J`.
  The colour is `L` for an interval that contains the least element of `J`, `R` for one that
  contains the greatest element of `J`, and `M` for all other intervals.

Let `S` be the associative algebra `A` at `M` with the modules `P` at `L` and `Q` at `R`.  On
`J = [-1, 1]` the value `T(a, b)` is equivalent to `A`, `T[-1, a)` to `P` and `T(b, 1]` to `Q`.  As
`T` carries disjoint unions to tensor products, these values determine the others, and `T(∅)` is a
unit object.  The line has no end points, and on `J = ℝ` the map `T` is the `E₁`-algebra of `A`.

See more: ayala-francis-factorization-homology p.17 ; ayala-francis-primer p.20 ; ayala-francis-primer p.21
Convention: an interval with the least element of `J` has the colour `L`, one with the greatest `R`, by Definition 3.19 and the proof of Lemma 3.20 of the primer, whose display exchanges the letters; `J` is an interval; `T` is compared with `S` on basic intervals, up to natural equivalence. -/
def IsAlgebraOf (J : Set ℝ) (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (S : assocRL.{u + 1}.1 ⟶ V) (T : (IntervalOp.{u} J).1 ⟶ V) : Prop :=
  IsOperadMap assocRL.2 q S ∧ IsSymMonFunctor (IntervalOp J).2 q T ∧
    IntervalOp.IsLocallyConstant J T ∧ AreNaturallyEquivalentOver q
      (nerveMap (IntervalFam.toOperators J) ≫ S) (IntervalFam.discs J ≫ T)

end ComparisonTheorems.IntervalAlgebra
