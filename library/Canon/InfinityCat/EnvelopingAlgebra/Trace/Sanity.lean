/-
Tests of the trace of an associative algebra.
-/
import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.HochschildTrace.TraceMap
import Canon.Lemmas.InfinityCat.HochschildTrace.Unique
import Canon.Lemmas.InfinityCat.HochschildTrace.Unit
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Commutative
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Values

/-!
# Tests of the trace of an associative algebra

In sets with the cartesian product the trace of a monoid is the set of its elements up to
`x y ∼ y x`: the conjugacy classes of a group, and a commutative monoid itself.  In general the
trace is unique up to equivalence, the algebra has a map to it that does not tell the multiplication
from the opposite one, and the trace of the unit is the unit.
-/

namespace InfinityCat.HochschildTraceSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory FoundationalLemmas MonoidTrace

/-! ### Commutative algebras as associative ones -/

section Underlying

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (H : (commutativeAlgebras q) _⦋0⦌)

/-- **A commutative algebra is an associative one.** -/
theorem isOperadMap_underlyingAssociative :
    IsOperadMap AssociativeCut.forgetMap q (underlyingAssociative q H) :=
  have h := isOperadMap_algebraSection q H
  ⟨congrArg (AssociativeCut.forgetMap ≫ ·) h.1, fun _ he ↦ h.2 _ ⟨he.1, isCoCartesianEdge_id _⟩⟩

/-- On intervals the associative algebra is the commutative algebra on the sets of their cells. -/
theorem cutNerve_comp_underlyingAssociative :
    AssociativeCut.simplexIso.hom ≫ cutNerve ≫ underlyingAssociative q H =
      NDelta.cut 1 ≫ algebraSection q H :=
  congrArg (· ≫ algebraSection q H) AssociativeCut.simplexMap_comp_cutNerve_comp_forgetMap

/-- **A monoid in sets underlies a commutative algebra exactly if it is commutative.** -/
theorem exists_underlyingAssociative_eq_iff (M : Type) [Monoid M] :
    (∃ H, underlyingAssociative TypeProd.proj H = monoidAlgebra M) ↔ ∀ x y : M, x * y = y * x :=
  exists_forgetMap_comp_iff M

end Underlying

/-! ### Traces of monoids in sets -/

/-- The apex of a cone on the intervals. -/
abbrev apex {V : SSet.{u}} (c : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ V) : V _⦋0⦌ :=
  c.app _ (nerveEquiv.symm (Join.right 0))

/-- **A monoid has a trace in sets**: its elements up to `x y ∼ y x`. -/
theorem exists_trace_monoid (M : Type) [Monoid M] :
    ∃ c, IsHochschildTrace TypeProd.proj (monoidAlgebra M) c ∧
      nerveEquiv (apex c) = ⟨1, fun _ ↦ Classes M⟩ :=
  ⟨_, isHochschildTrace_cone M, rfl⟩

/-- **Every trace of a monoid in sets** is one set, in bijection with the elements up to
`x y ∼ y x`. -/
theorem trace_monoid {M : Type} [Monoid M]
    {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd}
    (h : IsHochschildTrace TypeProd.proj (monoidAlgebra M) c) :
    ∃ S : Type, nerveEquiv (apex c) = ⟨1, fun _ ↦ S⟩ ∧ Nonempty (S ≃ Classes M) :=
  exists_equiv_classes M h

/-- The trace of a group is the set of its conjugacy classes. -/
theorem trace_group {G : Type} [Group G]
    {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd}
    (h : IsHochschildTrace TypeProd.proj (monoidAlgebra G) c) :
    ∃ S : Type, nerveEquiv (apex c) = ⟨1, fun _ ↦ S⟩ ∧ Nonempty (S ≃ ConjClasses G) :=
  let ⟨S, hS, ⟨e⟩⟩ := exists_equiv_classes G h
  ⟨S, hS, ⟨e.trans (classesEquivConjClasses G)⟩⟩

/-- The trace of the permutations of three points has three elements, so it is not the group, and
not a point. -/
theorem trace_perm {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd}
    (h : IsHochschildTrace TypeProd.proj (monoidAlgebra (Equiv.Perm (Fin 3))) c) :
    ∃ S : Type, nerveEquiv (apex c) = ⟨1, fun _ ↦ S⟩ ∧ Nat.card S = 3 :=
  let ⟨S, hS, ⟨e⟩⟩ := exists_equiv_classes _ h
  ⟨S, hS, (Nat.card_congr e).trans card_classes_perm⟩

/-- The trace of a commutative monoid is the monoid. -/
theorem trace_commMonoid {M : Type} [CommMonoid M]
    {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd}
    (h : IsHochschildTrace TypeProd.proj (monoidAlgebra M) c) :
    ∃ S : Type, nerveEquiv (apex c) = ⟨1, fun _ ↦ S⟩ ∧ Nonempty (S ≃ M) :=
  let ⟨S, hS, ⟨e⟩⟩ := exists_equiv_classes M h
  ⟨S, hS, ⟨e.trans (classesEquivSelf M)⟩⟩

/-! ### Traces in general -/

/-- **The trace of an associative algebra is unique up to equivalence**, in every symmetric monoidal
infinity-category. -/
theorem trace_unique {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V}
    {c c' : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ V} (h : IsHochschildTrace q T c)
    (h' : IsHochschildTrace q T c') : ∃ e : Edge (apex c) (apex c'), IsInvertibleEdge e :=
  h.exists_equivalence h'

/-- **The indices of a trace are a trace** in the nerve of the finite pointed sets, the terminal
symmetric monoidal infinity-category. -/
theorem trace_index {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V}
    {c : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ V} (h : IsHochschildTrace q T c) :
    IsHochschildTrace (𝟙 NFin.{u}) (T ≫ q) (c ≫ q) where
  isSymmetricMonoidal := inferInstance
  isOperadMap := ⟨(Category.comp_id _).trans h.isOperadMap.1, fun _ he ↦ ⟨(h.isOperadMap.2 _ he).1,
    isCoCartesianEdge_id _⟩⟩
  exists_folding := by
    obtain ⟨k, hk, hk₀, hk₁, -⟩ := h.exists_folding
    exact ⟨k ≫ q, (Category.comp_id _).trans hk, congrArg (· ≫ q) hk₀, congrArg (· ≫ q) hk₁,
      fun _ ↦ isCoCartesianEdge_id _⟩
  exists_legs := by
    obtain ⟨γ, hγ, h⟩ := h.exists_legs
    exact ⟨γ, (Category.comp_id _).trans hγ, h⟩
  isColimitOver := fun _ _ w hf hf' ↦ ⟨w, hf.symm.trans (Category.comp_id _), Category.comp_id _⟩

/-! ### Cones that are no traces -/

section NoTrace

/-- A cone whose apex has at most one element is no trace of the permutations of three points. -/
theorem not_trace_of_subsingleton {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd}
    {R : Type} [Subsingleton R] (hc : nerveEquiv (apex c) = ⟨1, fun _ ↦ R⟩) :
    ¬ IsHochschildTrace TypeProd.proj (monoidAlgebra (Equiv.Perm (Fin 3))) c := fun h ↦ by
  obtain ⟨S, hS, h₃⟩ := trace_perm h
  obtain rfl : S = R := congrFun (eq_of_heq (TypeProd.mk.inj (hS.symm.trans hc)).2) 0
  have h₁ : Nat.card S ≤ 1 := Finite.card_le_one_iff_subsingleton.2 inferInstance
  omega

/-- **The trace of one algebra is not that of another.** -/
theorem exists_trace_not_trace :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (T T' : assNerve.{1} ⟶ V) (c c' : _),
      IsHochschildTrace q T c ∧ IsHochschildTrace q T' c' ∧ ¬ IsHochschildTrace q T c' := by
  have : Subsingleton (Classes PUnit) := ⟨by rintro ⟨_⟩ ⟨_⟩; rfl⟩
  exact ⟨_, _, _, _, _, _, isHochschildTrace_cone _, isHochschildTrace_cone PUnit,
    not_trace_of_subsingleton (R := Classes PUnit) rfl⟩

/-- A transformation of families, such as the one to one-element sets, does not carry a trace to a
trace, even if the image is a colimit cone. -/
theorem exists_transformed_not_trace :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (T : assNerve.{1} ⟶ V) (c : _) (η : V ⊗ Δ[1] ⟶ V),
      η ≫ q = fst _ _ ≫ q ∧ ι₀ ≫ η = 𝟙 V ∧ IsHochschildTrace q T c ∧
        NerveCone.IsColimitOver q (c ≫ ι₁ ≫ η) ∧ ¬ IsHochschildTrace q T (c ≫ ι₁ ≫ η) := by
  let θ := toUnitSets (𝟭 TypeProd) (𝟙 TypeProd.index)
  have h₁ : ι₁ ≫ nerveHomotopy θ = nerveMap (TypeProd.index ⋙ unitSets) := ι₁_nerveHomotopy θ
  refine ⟨_, TypeProd.proj, _, nerveMap (cone (Equiv.Perm (Fin 3))), nerveHomotopy θ,
    (nerveHomotopy_whiskerRight θ TypeProd.index).trans ((nerveHomotopy_congr rfl rfl
      fun _ ↦ HEq.rfl).trans (nerveHomotopy_id TypeProd.index)), ι₀_nerveHomotopy θ,
    isHochschildTrace_cone _, ?_, ?_⟩
  · rw [h₁]
    exact NerveCone.isColimitOver_nerveMap (γ := cone _ ⋙ TypeProd.index ⋙ unitSets)
      (isColimitConeOver_of_unique (fun _ _ _ ↦ ⟨⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩⟩)
        fun _ ↦ ⟨⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩⟩)
  · rw [h₁]
    exact not_trace_of_subsingleton (R := PUnit) rfl

/-- **Not every cone on the bar construction is a trace**: for the permutations of three points the
one to a point is none. -/
theorem exists_cone_not_trace :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (T : assNerve.{1} ⟶ V) (c c' : _), IsHochschildTrace q T c ∧
      nerveMap (Join.inclLeft _ _) ≫ c' = nerveMap (Join.inclLeft _ _) ≫ c ∧ c' ≫ q = c ≫ q ∧
        ¬ IsHochschildTrace q T c' := by
  let P := Equiv.Perm (Fin 3)
  let t : classes P ⟶ unitSets.obj (FinPtd.of 1) := ⟨some, fun _ _ ↦ ⟨⟩⟩
  let γ : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ TypeProd :=
    Join.mkFunctor (barFamily P) ((Functor.const _).obj (unitSets.obj (FinPtd.of 1)))
      { app := fun p ↦ leg P p.1 ≫ t
        naturality := fun _ _ f ↦ ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t) (map_comp_leg P f.1))).trans (Category.comp_id _).symm }
  refine ⟨_, _, _, _, nerveMap γ, isHochschildTrace_cone P, rfl, congrArg nerveMap
    (show γ ⋙ TypeProd.index = cone P ⋙ TypeProd.index from CategoryTheory.Functor.hext
      (by rintro (X | i) <;> rfl) fun x y f ↦ ?_), not_trace_of_subsingleton rfl⟩
  induction f using Join.homInduction with
  | left => rfl
  | right => rfl
  | edge X i => exact heq_of_eq (funext fun j ↦ Option.bind_fun_some _)

/-- A colimit cone on the bar construction that forgets its members is no trace. -/
theorem exists_forgetting_not_trace :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (T : assNerve.{1} ⟶ V) (c c' : _)
      (γ : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{1}), IsHochschildTrace q T c ∧
        nerveMap (Join.inclLeft _ _) ≫ c' = nerveMap (Join.inclLeft _ _) ≫ c ∧
        NerveCone.IsColimitOver q c' ∧ c' ≫ q = nerveMap γ ∧ (γ.obj (.right 0)).card = 1 ∧
        ¬ IsHochschildTrace q T c' := by
  let P := Equiv.Perm (Fin 3)
  let γ : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ TypeProd :=
    Join.mkFunctor (barFamily P) ((Functor.const _).obj (unitSets.obj (FinPtd.of 1)))
      { app := fun p ↦ ⟨fun _ ↦ none, fun _ _ ↦ ⟨⟩⟩
        naturality := fun p _ f ↦ hom_ext_unitSets (funext fun i ↦ by
          exact Option.bind_fun_none _) }
  exact ⟨_, _, _, _, nerveMap γ, γ ⋙ TypeProd.index, isHochschildTrace_cone P, rfl,
    NerveCone.isColimitOver_nerveMap (isColimitConeOver_of_unique (fun _ _ h ↦ absurd rfl h)
      fun _ ↦ ⟨⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩⟩), rfl, rfl, not_trace_of_subsingleton rfl⟩

/-- A colimit cone on the bar construction whose apex has two members is no trace. -/
theorem exists_pair_not_trace :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (T : assNerve.{1} ⟶ V) (c c' : _)
      (γ : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{1}), IsHochschildTrace q T c ∧
        nerveMap (Join.inclLeft _ _) ≫ c' = nerveMap (Join.inclLeft _ _) ≫ c ∧
        NerveCone.IsColimitOver q c' ∧ c' ≫ q = nerveMap γ ∧
        (∀ x i, γ.map (Join.edge x 0) i ≠ none) ∧ ¬ IsHochschildTrace q T c' := by
  let t : classes PUnit ⟶ unitSets.obj (FinPtd.of 2) := ⟨fun _ ↦ some (0 : Fin 2), fun _ _ ↦ ⟨⟩⟩
  let γ : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ TypeProd :=
    Join.mkFunctor (barFamily PUnit) ((Functor.const _).obj (unitSets.obj (FinPtd.of 2)))
      { app := fun p ↦ leg PUnit p.1 ≫ t
        naturality := fun _ _ f ↦ ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t) (map_comp_leg PUnit f.1))).trans (Category.comp_id _).symm }
  refine ⟨_, _, _, _, nerveMap γ, γ ⋙ TypeProd.index, isHochschildTrace_cone PUnit, rfl,
    NerveCone.isColimitOver_nerveMap (isColimitConeOver_of_unique
      (fun _ _ _ ↦ ⟨⟨⟨fun _ _ ↦ ⟨⟩⟩, fun _ ↦ rfl⟩⟩) fun _ ↦ ⟨⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩⟩), rfl,
    fun X i h ↦ ?_, fun h ↦ ?_⟩
  · have e : ((leg PUnit X).index i).bind (fun _ ↦ some (0 : Fin 2)) = none := h
    rw [leg_index] at e
    exact nomatch e
  · obtain ⟨S, hS, -⟩ := trace_monoid h
    exact absurd (congrArg TypeProd.card hS) (by decide : (2 : ℕ) ≠ 1)

/-- The circles with all their cells sent to one point are no trace of the commutative algebra of
points: mirrored cells have to be put together. -/
theorem exists_circles_not_trace :
    ∃ γ : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{1},
      nerveMap (Join.inclLeft _ _ ⋙ γ) = doubleCircleMap ≫ AssociativeCut.forgetMap ∧
        (γ.obj (.right 0)).card = 1 ∧ (∀ x i, γ.map (Join.edge x 0) i ≠ none) ∧
        ¬ IsHochschildTrace (𝟙 NFin.{1}) AssociativeCut.forgetMap (nerveMap γ) := by
  refine ⟨Join.mkFunctor (DeltaN.doubleCircle ⋙ AssociativeCut.forgetOrders)
    ((Functor.const _).obj (FinPtd.of 1))
    { app := fun _ ↦ fun _ ↦ some (0 : Fin 1)
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl, fun _ _ ↦ nofun, fun h ↦ ?_⟩
  obtain ⟨k, hk, -, hk₁, -⟩ := h.exists_folding
  have e := (ι₁_nerveHomotopy DeltaN.circleFolding.{1}).symm.trans
    ((congrArg (ι₁ ≫ ·) hk).symm.trans ((congrArg (ι₁ ≫ ·) (Category.comp_id k)).trans hk₁))
  have h₃ : (3 : ℕ) = 4 := congrArg (fun φ : NDelta.{1} 1 ⟶ NFin.{1} ↦
    FinPtd.card (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (interval 1))))) e
  omega

/-- The nerve of a functor on the associative ∞-operad. -/
def fromAssociative {D : Type 1} [Category.{0} D] (F : Assoc ⥤ D) : assNerve.{1} ⟶ nerve D where
  app _ := ↾fun x ↦ x.down ⋙ F

/-- The reversal of the points of a set with an odd number of points. -/
def reverseOdd (n : ℕ) : FinPtd.of.{1} n ⟶ FinPtd.of n :=
  fun i : Fin n ↦ some (if n % 2 = 0 then i else i.rev)

/-- Reversing twice changes nothing. -/
theorem reverseOdd_comp (n : ℕ) : reverseOdd n ≫ reverseOdd n = 𝟙 _ := funext fun i ↦ by
  change some (if n % 2 = 0 then (if n % 2 = 0 then i else i.rev : Fin n)
    else (if n % 2 = 0 then i else i.rev : Fin n).rev) = some i
  split_ifs <;> simp

/-- With an even number of points nothing is reversed. -/
theorem reverseOdd_of_even {n : ℕ} (h : n % 2 = 0) : reverseOdd n = 𝟙 _ :=
  funext fun _ ↦ congrArg some (if_pos h)

/-- An involution in the middle of a composite cancels. -/
theorem comp_involution {D : Type 1} [Category.{0} D] {a b m c d : D} (s : a ⟶ b) (f : b ⟶ m)
    {r : m ⟶ m} (hr : r ≫ r = 𝟙 m) (g : m ⟶ c) (t : c ⟶ d) :
    s ≫ (f ≫ g) ≫ t = (s ≫ f ≫ r) ≫ r ≫ g ≫ t := by
  simp [reassoc_of% hr]

/-- The finite sets of the associative ∞-operad, those with an odd number of points reversed. -/
def reversed : Assoc ⥤ FinPtd.{1} where
  obj n := FinPtd.of n
  map {m n} f := reverseOdd m ≫ AssociativeCut.forgetOrders.{1}.map f ≫ reverseOdd n
  map_id n := by
    refine (congrArg (reverseOdd n ≫ · ≫ reverseOdd n)
      (AssociativeCut.forgetOrders.{1}.map_id n)).trans ?_
    exact reverseOdd_comp n
  map_comp {l m n} f g :=
    (congrArg (reverseOdd l ≫ · ≫ reverseOdd n)
      (AssociativeCut.forgetOrders.{1}.map_comp f g)).trans
      (comp_involution _ _ (reverseOdd_comp m) _ _)

/-- The map from three points to one that keeps the first point. -/
def firstOfThree : Ass.Hom 3 1 :=
  Ass.ofOrdering [0] (List.nodup_singleton _)

/-- **A map that has the values of an algebra at the circles, but is no algebra, has no trace.** -/
theorem exists_values_not_trace :
    ∃ (T T' : assNerve.{1} ⟶ NFin.{1}) (c : _), IsHochschildTrace (𝟙 NFin.{1}) T c ∧
      doubleCircleMap ≫ T' = doubleCircleMap ≫ T ∧ ¬ IsHochschildTrace (𝟙 NFin.{1}) T' c := by
  have e : DeltaN.doubleCircle.{1} ⋙ reversed =
      DeltaN.doubleCircle.{1} ⋙ AssociativeCut.forgetOrders :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq (by
      change reverseOdd (2 * (X.unop.shape 0).len + 1 + 1) ≫ _ ≫
        reverseOdd (2 * (Y.unop.shape 0).len + 1 + 1) = _
      rw [reverseOdd_of_even (by omega), reverseOdd_of_even (by omega)]
      exact (Category.id_comp _).trans (Category.comp_id _))
  refine ⟨_, fromAssociative reversed, _, trace_index (isHochschildTrace_cone PUnit),
    congrArg nerveMap e, fun h ↦ ?_⟩
  have h' : (assEdge.{1} firstOfThree).down ⋙ reversed =
      (assEdge.{1} firstOfThree).down ⋙ AssociativeCut.forgetOrders :=
    congrArg (fun φ ↦ φ.app (op ⦋1⦌) (assEdge firstOfThree)) h.isOperadMap.1
  have h₁ : reversed.map (X := (3 : ℕ)) (Y := (1 : ℕ)) firstOfThree =
      AssociativeCut.forgetOrders.{1}.map (X := (3 : ℕ)) (Y := (1 : ℕ)) firstOfThree :=
    eq_of_heq (Functor.hcongr_hom h' (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1))
  exact nomatch (congrFun h₁ (0 : Fin 3) : (none : Option (Fin 1)) = some 0)

/-- The finite pointed sets with a truth value. -/
abbrev WithValue : Type 1 :=
  ((Functor.const FinPtd.{1}).obj (ULift.{1} Bool)).Elements

/-- The finite pointed sets with the value `true`. -/
def withTrue : FinPtd.{1} ⥤ WithValue where
  obj n := ⟨n, ⟨true⟩⟩
  map f := ⟨f, rfl⟩

/-- **Without a unit there are no traces**: with two objects over each finite pointed set the image
of a trace is none. -/
theorem exists_image_not_trace :
    ∃ (D : FinPtd.{1} ⥤ Type 1) (s : FinPtd.{1} ⥤ D.Elements) (T : assNerve.{1} ⟶ NFin.{1}) (c : _),
      s ⋙ CategoryOfElements.π D = 𝟭 _ ∧ IsHochschildTrace (𝟙 NFin.{1}) T c ∧
        ¬ IsHochschildTrace (nerveMap (CategoryOfElements.π D)) (T ≫ nerveMap s) (c ≫ nerveMap s) :=
  ⟨_, withTrue, _, _, rfl, trace_index (isHochschildTrace_cone PUnit), fun h ↦
    SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_const.2
      h.isSymmetricMonoidal⟩

end NoTrace

end InfinityCat.HochschildTraceSanity

namespace Supplements.HochschildTrace

universe u

open CategoryTheory SSet Simplicial Opposite FurtherTheory InfinityCat HochschildTraceSanity

/-! ### Commutative algebras and the order of the factors -/

section Underlying

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (H : (commutativeAlgebras q) _⦋0⦌)

/-- **The associative algebra underlying a commutative one is its own opposite.** -/
theorem oppositeAlgebra_underlyingAssociative :
    oppositeAlgebra (underlyingAssociative q H) = underlyingAssociative q H :=
  rfl

/-- The factors may be multiplied in any order. -/
theorem underlyingAssociative_assEdge {m n : ℕ} {f g : Ass.Hom m n}
    (h : f.toFinPointed = g.toFinPointed) :
    (underlyingAssociative q H).app _ (assEdge f) =
      (underlyingAssociative q H).app _ (assEdge g) := by
  have e : AssociativeCut.forgetOrders.{u}.map (X := m) (Y := n) f =
      AssociativeCut.forgetOrders.{u}.map (X := m) (Y := n) g :=
    funext fun i ↦ congrArg (fun k : FinPointed.of m ⟶ FinPointed.of n ↦ k.hom.toFun (some i)) h
  refine congrArg ((algebraSection q H).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  exact e.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end Underlying

/-! ### The trace map and the trace of the unit -/

section Trace

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **The trace map**: the algebra has a map `t` to its trace whose composites with the
multiplication and with the opposite multiplication agree. -/
theorem trace_map {T : assNerve.{u} ⟶ V} {c : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ V}
    (h : IsHochschildTrace q T c) :
    ∃ (t : Edge (T.app _ (assVertex 1)) (apex c)) (e : Edge (T.app _ (assVertex 2)) (apex c)),
      q.app _ t.edge = NFin.σ 0 (NFin.pt 1) ∧
        Nonempty (Edge.CompStruct ((arrow (Ass.ofOrdering [0, 1] (by decide))).map T) t e) ∧
        Nonempty (Edge.CompStruct ((arrow (Ass.ofOrdering [1, 0] (by decide))).map T) t e) :=
  exists_traceMap h

/-- **The trace of the unit is the unit**, in every symmetric monoidal infinity-category. -/
theorem exists_trace_unit (hq : IsSymmetricMonoidal q) {σ : NFin.{u} ⟶ V} (hσ : σ ≫ q = 𝟙 _)
    (h : ∀ e, IsCoCartesianEdge q (σ.app (op ⦋1⦌) e)) :
    ∃ c, IsHochschildTrace q (AssociativeCut.forgetMap ≫ σ) c ∧ apex c = σ.app _ (NFin.pt 1) :=
  ⟨_, isHochschildTrace_of_isCoCartesianEdge hq hσ h,
    congrArg (σ.app (op ⦋0⦌)) (nerveEquiv.injective rfl)⟩

/-- The trivial algebra has a trace, and it has one member. -/
theorem exists_trace_trivial :
    ∃ γ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{u}, (γ.obj (.right 0)).card = 1 ∧
      IsHochschildTrace (𝟙 NFin.{u}) AssociativeCut.forgetMap (nerveMap γ) :=
  ⟨TrivialTrace.cone, rfl, TrivialTrace.isHochschildTrace_cone⟩

end Trace

end Supplements.HochschildTrace
