import Canon.AlgebraicTopology.ModelCategory.QuillenEquivalence
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory Limits
open HomotopicalAlgebra
open MonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology
namespace ModelCategory.QuillenEquivalence

section TruncatedSet

/-- In `Type`, injections have the left lifting property against surjections. -/
theorem types_hasLiftingProperty {S T U V : Type}
    (j : S ⟶ T) (q : U ⟶ V) (inj : Function.Injective j)
    (surj : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {u v} sq => ?_⟩
  -- choose the diagonal one point at a time, following `u` on the image of `j`
  have pointwise : ∀ t : T, ∃ x : U, q x = v t ∧ ∀ s : S, j s = t → x = u s := by
    intro t
    rcases Classical.em (∃ s, j s = t) with ⟨s, rfl⟩ | hout
    · refine ⟨u s, ?_, fun s' e => by rw [inj e]⟩
      simpa using ConcreteCategory.congr_hom sq.w s
    · obtain ⟨x, hx⟩ := surj (v t)
      exact ⟨x, hx, fun s e => (hout ⟨s, e⟩).elim⟩
  choose d below above using pointwise
  refine ⟨⟨⟨TypeCat.ofHom d, ?_, ?_⟩⟩⟩
  · ext s
    exact above (j s) s rfl
  · ext t
    exact below t

/-- A map of types with empty target has the left lifting property against every map. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type}
    (j : S ⟶ T) (q : U ⟶ V) [IsEmpty T] :
    HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨⟨TypeCat.ofHom fun t => isEmptyElim t, ?_, ?_⟩⟩⟩⟩
  · ext s
    exact (IsEmpty.false (j s)).elim
  · ext t
    exact (IsEmpty.false t).elim

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map
counts as one when its source and target are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun A B _ => (Nonempty A ↔ Nonempty B)⟩

/-- The fibrations for the (−1)-truncated model structure: the surjections, and the maps
out of an empty type. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun A _ q => IsEmpty A ∨ Function.Surjective q⟩

/-- The cofibrations for the (−1)-truncated model structure are the monomorphisms of
types, that is, the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨.monomorphisms Type⟩

attribute [local instance]
  truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (g : S ⟶ T) :
    weakEquivalences Type g ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.refl _

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (g : S ⟶ T) :
    fibrations Type g ↔ IsEmpty S ∨ Function.Surjective g :=
  Iff.refl _

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff {S T : Type} (g : S ⟶ T) :
    cofibrations Type g ↔ Function.Injective g :=
  mono_iff_injective g

/-- Trivial fibrations in the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (g : S ⟶ T)
    (triv : trivialFibrations Type g) :
    Function.Surjective g := by
  obtain ⟨isFib, isWeq⟩ := triv
  intro t
  obtain ⟨s⟩ := ((trunc_weakEquivalences_iff g).1 isWeq).2 ⟨t⟩
  rcases (trunc_fibrations_iff g).1 isFib with hS | onto
  · exact (hS.false s).elim
  · exact onto t

/-- Two-out-of-three holds for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h k := ⟨fun s => k.1 (h.1 s), fun u => h.2 (k.2 u)⟩
  of_postcomp _ _ k hk := ⟨fun s => k.2 (hk.1 s), fun t => hk.2 (k.1 t)⟩
  of_precomp _ _ h hk := ⟨fun t => hk.1 (h.2 t), fun u => h.1 (hk.2 u)⟩

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ρ weq => by
    refine ⟨fun ⟨s⟩ => ?_, fun ⟨t⟩ => ?_⟩
    · obtain ⟨w⟩ := weq.1 ⟨ρ.i.left s⟩
      exact ⟨ρ.r.right w⟩
    · obtain ⟨w⟩ := weq.2 ⟨ρ.i.right t⟩
      exact ⟨ρ.r.left w⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ρ isFib => by
    rcases isFib with hempty | onto
    · exact Or.inl ⟨fun s => hempty.false (ρ.i.left s)⟩
    · refine Or.inr fun t => ?_
      obtain ⟨w, hw⟩ := onto (ρ.i.right t)
      have step₁ := ConcreteCategory.congr_hom ρ.r.w w
      have step₂ := congrArg (fun v => ρ.r.right v) hw
      have step₃ := ConcreteCategory.congr_hom ρ.retract_right t
      exact ⟨ρ.r.left w, (step₁.trans step₂).trans step₃⟩⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  show (MorphismProperty.monomorphisms Type).IsStableUnderRetracts from inferInstance

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  have jinj := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
  have jweq := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with hU | onto
  · rcases isEmpty_or_nonempty T with hT | hT
    · exact types_hasLiftingProperty_of_isEmpty j q
    · -- a point of `S` would be sent into the empty type `U`, so no square exists
      obtain ⟨s⟩ := jweq.2 hT
      exact ⟨fun {u _} _ => (hU.false (u s)).elim⟩
  · exact types_hasLiftingProperty j q jinj onto

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a, every map `S ⟶ T` is a trivial cofibration followed by a fibration; the
middle object is `S ⊕ (S × T)`. -/
instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {S T} g => ?_⟩
  have isFib : IsEmpty (S ⊕ (S × T)) ∨
      Function.Surjective (Sum.elim (fun s : S => g s) (fun w : S × T => w.2)) := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
    · exact Or.inl inferInstance
    · exact Or.inr fun t => ⟨Sum.inr (s, t), rfl⟩
  refine ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => g s) (fun w => w.2)), ?_, ⟨?_, ?_⟩, isFib⟩⟩
  · ext
    rfl
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩, fun ⟨w⟩ => ⟨Sum.elim id Prod.fst w⟩⟩

/-- Axiom CM5b, every map `S ⟶ T` is a cofibration followed by a trivial fibration; the
middle object is `S ⊕ T`. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {S T} g => ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => g s) id), ?_, ?_, ⟨?_, ?_⟩⟩⟩⟩
  · ext
    rfl
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact Or.inr fun t => ⟨Sum.inr t, rfl⟩
  · exact ⟨fun ⟨w⟩ => ⟨Sum.elim (fun s => g s) id w⟩, fun ⟨t⟩ => ⟨Sum.inr t⟩⟩

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injections,
the weak equivalences are the maps `g : S ⟶ T` with `Nonempty S ↔ Nonempty T`, and the fibrations
are the surjections together with all maps whose source is empty. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- Taking the product with `Bool` neither creates nor destroys inhabitedness. -/
theorem nonempty_tensorLeft_iff (S : Type) :
    Nonempty ((tensorLeft Bool).obj S) ↔ Nonempty S := by
  constructor
  · rintro ⟨w⟩
    exact ⟨(w : Bool × S).2⟩
  · rintro ⟨s⟩
    exact ⟨((true, s) : Bool × S)⟩

/-- The internal hom `Bool → T` is inhabited exactly when `T` is. One direction evaluates
at `true`; the other takes a constant map, obtained by currying the projection `Bool ⊗ T ⟶ T`. -/
theorem nonempty_ihom_iff (T : Type) :
    Nonempty ((ihom Bool).obj T) ↔ Nonempty T := by
  constructor
  · rintro ⟨k⟩
    exact ⟨(ihom.ev Bool).app T ((true, k) : Bool × (ihom Bool).obj T)⟩
  · rintro ⟨t⟩
    exact ⟨(ihom Bool).map (CartesianMonoidalCategory.snd Bool T) ((ihom.coev Bool).app T t)⟩

/-- The functor `Bool × -` sends injections to injections. -/
theorem injective_tensorLeft {S T : Type} (g : S ⟶ T)
    (inj : Function.Injective g) :
    Function.Injective ((tensorLeft Bool).map g) := by
  intro v w e
  obtain ⟨efst, esnd⟩ :=
    Prod.mk.inj (show (v.1, g v.2) = (w.1, g w.2) from e)
  exact Prod.ext efst (inj esnd)

/-- The class `WeakEquivalence` for the (−1)-truncated structure, spelled out for a map
between arbitrary types. -/
theorem trunc_weakEquivalence_iff {S T : Type} (g : S ⟶ T) :
    WeakEquivalence g ↔ (Nonempty S ↔ Nonempty T) :=
  (weakEquivalence_iff g).trans (trunc_weakEquivalences_iff g)

end TruncatedSet

attribute [local instance]
  truncCofibrations truncFibrations truncWeakEquivalences truncModelCategory

/-- The adjunction `Bool × - ⊣ (Bool → -)` is Quillen for the (−1)-truncated model structure on
types (Riehl–Verity, *Elements*, Example C.1.4). Indeed `Bool × -` keeps injections injective, and
`Bool × S` is inhabited exactly when `S` is. -/
theorem trunc_isQuillen_prodBool :
    (ihom.adjunction Bool).IsQuillen where
  cofibrations_le _ _ g hg := (trunc_cofibrations_iff _).2 <|
    injective_tensorLeft g <| (trunc_cofibrations_iff g).1 hg
  trivialCofibrations_le S T g hg := by
    obtain ⟨isCof, isWeq⟩ := hg
    have inj := injective_tensorLeft g ((trunc_cofibrations_iff g).1 isCof)
    have inhabited_iff :
        Nonempty ((tensorLeft Bool).obj S) ↔ Nonempty ((tensorLeft Bool).obj T) :=
      calc
        Nonempty ((tensorLeft Bool).obj S) ↔ Nonempty S := nonempty_tensorLeft_iff S
        _ ↔ Nonempty T := (trunc_weakEquivalences_iff g).1 isWeq
        _ ↔ Nonempty ((tensorLeft Bool).obj T) := (nonempty_tensorLeft_iff T).symm
    exact ⟨(trunc_cofibrations_iff _).2 inj,
      (trunc_weakEquivalences_iff ((tensorLeft Bool).map g)).2 inhabited_iff⟩

/-- The adjunction `Bool × - ⊣ (Bool → -)` is a Quillen equivalence for the (−1)-truncated model
structure on types: for a map `Bool × S ⟶ T` and for its adjunct `S ⟶ (Bool → T)` alike, being a
weak equivalence says that `S` is inhabited exactly when `T` is. -/
theorem trunc_isQuillenEquivalence_prodBool :
    (ihom.adjunction Bool).IsQuillenEquivalence :=
  { toIsQuillen := trunc_isQuillen_prodBool, weakEquivalence_iff := fun _ _ _ _ _ => by
      rw [trunc_weakEquivalence_iff, trunc_weakEquivalence_iff,
        nonempty_ihom_iff, nonempty_tensorLeft_iff] }

/-- The class of (−1)-connected objects in the (−1)-truncated model category of types, namely the
inhabited types. -/
def truncConnected : ObjectProperty Type :=
  fun A => Nonempty A

/-- The adjunction `Bool × - ⊣ (Bool → -)` is a connective Quillen equivalence for the
(−1)-truncated model structure on types, where both sides use the class of (−1)-connected
(inhabited) types. This class is invariant under weak equivalence, both functors preserve it, and
it contains `PUnit` but not `Empty`. -/
theorem trunc_isConnectiveQuillenEquivalence_prodBool :
    (ihom.adjunction Bool).IsConnectiveQuillenEquivalence
      truncConnected truncConnected :=
  { toIsQuillen := trunc_isQuillen_prodBool,
    prop_iff := fun _ _ k _ => (trunc_weakEquivalence_iff k).1 inferInstance,
    prop_iff' := fun _ _ k _ => (trunc_weakEquivalence_iff k).1 inferInstance,
    map_prop := fun A _ hA => (nonempty_tensorLeft_iff A).2 hA,
    map_prop' := fun B _ hB => (nonempty_ihom_iff B).2 hB,
    weakEquivalence_iff := fun A B _ _ _ _ k =>
      trunc_isQuillenEquivalence_prodBool.weakEquivalence_iff A B k }

/-- The class `truncConnected` is a proper one: it holds of `PUnit` and fails for `Empty`. -/
theorem truncConnected_punit_not_empty :
    truncConnected PUnit ∧ ¬ truncConnected Empty := by
  constructor
  · exact ⟨PUnit.unit⟩
  · rintro ⟨z⟩
    exact z.elim

end ModelCategory.QuillenEquivalence
end HT.Witnesses.AlgebraicTopology

