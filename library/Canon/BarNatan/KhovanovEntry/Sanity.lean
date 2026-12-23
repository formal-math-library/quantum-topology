import Canon.BarNatan.KhovanovEntry
import Canon.Lemmas.BarNatan.KhovanovMatrix

/-!
# Tests for the matrix entries of Khovanov's topological field theory

The structure constants of Khovanov's Frobenius algebra on the two disks and the two pairs of
pants, the handle as multiplication by `2 v₋`, the values `0`, `2` and `0` of the closed surfaces
of genus `0`, `1` and `2`, and the two laws of a functor.
-/

namespace BarNatan

namespace KhovanovEntrySanity

/-- A collection of `n` loops. -/
def circles (n : ℕ) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin n⟩

/-- The connected surface of genus `g` between two collections of loops, as a cobordism. -/
def connected (a b g : ℕ) : Cobordism (circles a) (circles b) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The closed connected surface of genus `g`. -/
def closedSurface (g : ℕ) : Cobordism (circles 0) (circles 0) :=
  { connected 0 0 0 with closed := {g} }

/-- The unit: the disk bounded by a top loop takes `1` to `v₊`. -/
theorem entry_unit : (connected 0 1 0).khovanovEntry ∅ ∅ = 1 ∧
    (connected 0 1 0).khovanovEntry ∅ {(0 : Fin 1)} = 0 := by
  decide

/-- The counit: the disk bounded by a bottom loop takes `v₊` to `0` and `v₋` to `1`. -/
theorem entry_counit : (connected 1 0 0).khovanovEntry ∅ ∅ = 0 ∧
    (connected 1 0 0).khovanovEntry {(0 : Fin 1)} ∅ = 1 := by
  decide

/-- The cylinder takes `v₊` to `v₊` and `v₋` to `v₋`. -/
theorem entry_cylinder : ∀ S S' : Finset (circles 1).Loop,
    (connected 1 1 0).khovanovEntry S S' = if S = S' then 1 else 0 := by
  decide

/-- The product: `v₊` is the unit and `v₋ * v₋ = 0`. -/
theorem entry_mul : ∀ S : Finset (circles 2).Loop, ∀ S' : Finset (circles 1).Loop,
    (connected 2 1 0).khovanovEntry S S' = if S.card = S'.card then 1 else 0 := by
  decide

/-- The coproduct: `v₊ ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊` and `v₋ ↦ v₋ ⊗ v₋`. -/
theorem entry_comul : ∀ S : Finset (circles 1).Loop, ∀ S' : Finset (circles 2).Loop,
    (connected 1 2 0).khovanovEntry S S' = if S'.card = S.card + 1 then 1 else 0 := by
  decide

/-- The handle multiplies by `2 v₋`. -/
theorem entry_handle : ∀ S S' : Finset (circles 1).Loop,
    (connected 1 1 1).khovanovEntry S S' = if S = ∅ ∧ S'.card = 1 then 2 else 0 := by
  decide

/-- The closed surfaces of genus `0`, `1` and `2` have the values `0`, `2` and `0`. -/
theorem entry_closed : (closedSurface 0).khovanovEntry ∅ ∅ = 0 ∧
    (closedSurface 1).khovanovEntry ∅ ∅ = 2 ∧ (closedSurface 2).khovanovEntry ∅ ∅ = 0 := by
  decide

/-- The matrix of a composite is the product of the matrices, for any two cobordisms. -/
theorem entry_comp {O O' O'' : Smoothing 0} (C : Cobordism O O') (C' : Cobordism O' O'')
    (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    (C.comp C').khovanovEntry S S'' =
      ∑ S' : Finset O'.Loop, C.khovanovEntry S S' * C'.khovanovEntry S' S'' :=
  Cobordism.khovanovEntry_comp C C' S S''

/-- The product cobordism on any collection of loops has the identity matrix. -/
theorem entry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    (Cobordism.id O).khovanovEntry S S' = if S = S' then 1 else 0 :=
  Cobordism.khovanovEntry_id O S S'

end KhovanovEntrySanity

end BarNatan
