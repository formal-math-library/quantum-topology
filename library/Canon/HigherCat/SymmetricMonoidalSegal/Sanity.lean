import Canon.HigherCat.SymmetricMonoidalSegal
import Canon.HigherCat.Gamma.Sanity
import Canon.Lemmas.HigherCat.DiscreteSpacePi

/-!
# Tests for symmetric monoidal n-fold Segal spaces up to Dwyer–Kan equivalence

* Every symmetric monoidal n-fold Segal space in the levelwise sense, `IsSymmetricMonoidal`, is
  one in the sense of this notion, and for `n = 0`, where the values are spaces, the two
  conditions are the same. So a commutative monoid, as discrete spaces constant in all
  directions, is an example, and so are the natural numbers with their order, whose value at
  `⟨1⟩` is not constant in its simplicial direction.
* The condition is weaker than the levelwise one when the values are not complete: the constant
  `Γ`-object on the nerve, with discrete levels, of the category with two objects and exactly one
  arrow between any two of them is a symmetric monoidal 1-fold Segal space in the sense of this
  notion, its Segal maps being the diagonal maps of a contractible groupoid into its powers,
  which are Dwyer–Kan equivalences; it is not one in the levelwise sense.
* The value at `⟨0⟩` is equivalent to the point: every map from it to an n-uple simplicial space
  whose levels are points is a Dwyer–Kan equivalence.
* The constant `Γ`-object on a discrete space is symmetric monoidal only for a one-point space:
  not for the empty space and not for two points.
* The Segal maps alone do not suffice: for the tuples of elements of a commutative monoid put in
  the second of two directions all Segal maps are Dwyer–Kan equivalences, but the values are no
  2-fold Segal spaces as soon as the monoid has two different elements.
-/

namespace HigherCat

namespace SymmetricMonoidalSegalSanity

universe u

open CategoryTheory Simplicial Opposite Limits NUpleSimplicialSpace

/-! ### The levelwise condition is stronger -/

/-- A symmetric monoidal n-fold Segal space in the levelwise sense, whose Segal maps are weak
homotopy equivalences at every multi-index, is one in the sense of Dwyer–Kan equivalences. -/
theorem isSymmetricMonoidalSegal_of_isSymmetricMonoidal {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (h : IsSymmetricMonoidal A) :
    IsSymmetricMonoidalSegal A :=
  ⟨h.1, fun m => isDwyerKanEquivalence_pi_lift_of_isSymmetricMonoidal h m⟩

/-- With no simplicial direction the values are spaces, a Dwyer–Kan equivalence is a weak
homotopy equivalence, and the two conditions are the same. -/
theorem isSymmetricMonoidalSegal_zero_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) :
    IsSymmetricMonoidalSegal A ↔ IsSymmetricMonoidal A := by
  refine ⟨fun h => ⟨h.1, fun m k => ?_⟩, isSymmetricMonoidalSegal_of_isSymmetricMonoidal⟩
  obtain rfl : k = op (zeroIndex 0) := Opposite.unop_injective (funext fun i => i.elim0)
  exact (isWeakEquivalence_pi_lift_app_iff _ _ _).1 (h.2 m)

/-- A commutative monoid, as a discrete space constant in all directions, is a symmetric
monoidal n-fold Segal space. -/
theorem isSymmetricMonoidalSegal_monoidGamma (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidalSegal (monoidGamma n M) :=
  isSymmetricMonoidalSegal_of_isSymmetricMonoidal (isSymmetricMonoidal_monoidGamma n M)

/-- The natural numbers under addition, ordered as usual, are a symmetric monoidal 1-fold Segal
space whose underlying Segal space, the value at `⟨1⟩`, is not constant in its simplicial
direction. -/
theorem isSymmetricMonoidalSegal_orderedGamma_nat_and_not_isEssentiallyConstant :
    IsSymmetricMonoidalSegal (orderedGamma (Multiplicative ℕ)) ∧
      ¬ IsEssentiallyConstant ((orderedGamma (Multiplicative ℕ)).obj (1 : ℕ)) :=
  ⟨isSymmetricMonoidalSegal_of_isSymmetricMonoidal
      isSymmetricMonoidal_orderedGamma_nat_and_not_isEssentiallyConstant.1,
    isSymmetricMonoidal_orderedGamma_nat_and_not_isEssentiallyConstant.2⟩

/-! ### Segal maps that are Dwyer–Kan equivalences and no levelwise weak equivalences -/

/-- The constant `Γ`-object on the nerve, with discrete levels, of the category with the
elements of a nonempty type as objects and exactly one arrow between any two of them is a
symmetric monoidal 1-fold Segal space: its Segal maps are the diagonal maps of this nerve into
its powers. -/
theorem isSymmetricMonoidalSegal_const_discreteSpace_nerve_codiscrete (T : Type u) [Nonempty T] :
    IsSymmetricMonoidalSegal ((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (Codiscrete T)))) := by
  refine ⟨fun _ => isNFoldSegal_discreteSpace_nerve _, fun m => ?_⟩
  have e : (Pi.lift fun β : Fin m => ((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (Codiscrete T)))).map (SegalGamma.segalMorphism m β)) =
      discreteSpace.map (Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T))) ≫
        piComparison discreteSpace.{u} fun _ : Fin m => nerve (Codiscrete T) :=
    pi_lift_id_discreteSpace_obj (nerve (Codiscrete T)) m
  rw [e]
  have := isIso_piComparison_discreteSpace fun _ : Fin m => nerve (Codiscrete T)
  exact (isDwyerKanEquivalence_discreteSpace_map_pi_lift_id T m).comp_isIso _

/-- The constant `Γ`-object on the nerve, with discrete levels, of the category with two objects
and exactly one arrow between any two of them is a symmetric monoidal 1-fold Segal space. -/
theorem isSymmetricMonoidalSegal_const_discreteSpace_nerve_codiscrete_bool :
    IsSymmetricMonoidalSegal ((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (Codiscrete Bool)))) :=
  isSymmetricMonoidalSegal_const_discreteSpace_nerve_codiscrete Bool

/-- Dwyer–Kan equivalences ask less than levelwise weak equivalences: the constant `Γ`-object on
the nerve of the category with two objects and exactly one arrow between any two of them is a
symmetric monoidal 1-fold Segal space, but not one in the levelwise sense, since its Segal map
for `m = 0` sends the two objects to one point. -/
theorem isSymmetricMonoidalSegal_and_not_isSymmetricMonoidal_const_discreteSpace :
    IsSymmetricMonoidalSegal ((Functor.const SegalGamma).obj
        (discreteSpace.obj (nerve (Codiscrete Bool)))) ∧
      ¬ IsSymmetricMonoidal ((Functor.const SegalGamma).obj
        (discreteSpace.obj (nerve (Codiscrete Bool)))) :=
  ⟨isSymmetricMonoidalSegal_const_discreteSpace_nerve_codiscrete Bool,
    isDwyerKanEquivalence_pi_lift_and_not_isSymmetricMonoidal_const_discreteSpace.2.2⟩

/-! ### The value at `⟨0⟩` -/

/-- The value at `⟨0⟩` of a symmetric monoidal n-fold Segal space is equivalent to the point:
every map from it to an n-uple simplicial space all of whose levels are points is a Dwyer–Kan
equivalence. -/
theorem isDwyerKanEquivalence_of_isTerminal_of_isSymmetricMonoidalSegal {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (h : IsSymmetricMonoidalSegal A)
    {Y : NUpleSimplicialSpace.{u} n} (hY : ∀ K, Nonempty (IsTerminal (Y.obj K)))
    (f : A.obj (0 : ℕ) ⟶ Y) : IsDwyerKanEquivalence f := by
  have hP : ∀ K, IsTerminal ((∏ᶜ fun _ : Fin 0 => A.obj (1 : ℕ)).obj K) := fun K =>
    isTerminalPiFinZeroObj _ K
  let g : (∏ᶜ fun _ : Fin 0 => A.obj (1 : ℕ)) ⟶ Y :=
    { app := fun K => (hY K).some.from _
      naturality := fun K K' φ => (hY K').some.hom_ext _ _ }
  have : ∀ K, IsIso (g.app K) := fun K =>
    ⟨(hP K).from _, (hP K).hom_ext _ _, (hY K).some.hom_ext _ _⟩
  have : IsIso g := NatIso.isIso_of_isIso_app g
  have e : f = (Pi.lift fun β : Fin 0 => A.map (SegalGamma.segalMorphism 0 β)) ≫ g := by
    ext K : 2
    exact (hY K).some.hom_ext _ _
  rw [e]
  exact (h.2 0).comp_isIso g

/-! ### Discrete spaces -/

/-- The constant `Γ`-object on a set `S`, as a discrete space constant in all directions, is a
symmetric monoidal n-fold Segal space only when `S` has exactly one element: the value at `⟨0⟩`
has to be equivalent to the point. -/
theorem isSymmetricMonoidalSegal_const_discrete_iff (n : ℕ) (S : Type u) :
    IsSymmetricMonoidalSegal ((Functor.const SegalGamma).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const (Type u)).obj S))) ↔ Nonempty (Unique S) := by
  refine ⟨fun h => ?_, fun h => isSymmetricMonoidalSegal_of_isSymmetricMonoidal
    ((isSymmetricMonoidal_const_discrete_iff n S).2 h)⟩
  have hT : ∀ K : (Fin n → SimplexCategory)ᵒᵖ, Nonempty (IsTerminal
      (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        (discrete.obj PUnit.{u + 1})).obj K)) := fun _ =>
    ⟨IsTerminal.ofUniqueHom (fun _ => { app := fun _ => ↾fun _ => PUnit.unit })
      fun _ _ => by
        ext
        rfl⟩
  have hd := isDwyerKanEquivalence_of_isTerminal_of_isSymmetricMonoidalSegal h hT
    ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾fun _ : S => PUnit.unit)))
  obtain ⟨hi, hs⟩ := (isDwyerKanEquivalence_const_discrete_iff n
    (fun _ : S => PUnit.unit)).1 hd
  obtain ⟨s, -⟩ := hs PUnit.unit
  exact ⟨⟨⟨s⟩, fun t => hi rfl⟩⟩

/-- The constant `Γ`-object on the discrete space with two points is not a symmetric monoidal
n-fold Segal space. -/
theorem not_isSymmetricMonoidalSegal_const_discrete_bool (n : ℕ) :
    ¬ IsSymmetricMonoidalSegal ((Functor.const SegalGamma).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const Type).obj Bool))) :=
  fun h => by
    obtain ⟨u⟩ := (isSymmetricMonoidalSegal_const_discrete_iff n Bool).1 h
    exact Bool.noConfusion ((u.uniq true).trans (u.uniq false).symm)

/-! ### The values have to be n-fold Segal spaces -/

/-- The Segal maps of the tuples of elements of a commutative monoid put in the second of two
directions are Dwyer–Kan equivalences. -/
theorem isDwyerKanEquivalence_pi_lift_tuplesSecond (M : Type u) [AddCommMonoid M] (m : ℕ) :
    IsDwyerKanEquivalence
      (Pi.lift fun β : Fin m => (tuplesSecond M).map (SegalGamma.segalMorphism m β)) := by
  have hK : ∀ (j : SegalGamma) k, SSet.KanComplex (((tuplesSecond M).obj j).obj k) :=
    fun _ _ => discrete_kanComplex _
  exact isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (hK _)
    (kanComplex_pi_obj _ (fun _ => hK _))
    (fun k => (isWeakEquivalence_pi_lift_app_iff _ _ k).2
      (isWeakEquivalence_pi_lift_tuplesSecond M m k))

/-- The tuples of elements of a monoid with two different elements, put in the second
direction, are not a symmetric monoidal 2-fold Segal space, although all their Segal maps are
Dwyer–Kan equivalences: the values are not 2-fold Segal spaces. -/
theorem not_isSymmetricMonoidalSegal_tuplesSecond (M : Type u) [AddCommMonoid M] [Nontrivial M] :
    ¬ IsSymmetricMonoidalSegal (tuplesSecond M) :=
  fun h => not_isNFoldSegal_tuplesSecond_obj_one M (h.1 _)

end SymmetricMonoidalSegalSanity

end HigherCat
