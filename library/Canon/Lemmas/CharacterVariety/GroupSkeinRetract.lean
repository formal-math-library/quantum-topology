/-
The skein algebra of a retract of a group.
-/
import Canon.Lemmas.CharacterVariety.GroupSkein

/-!
# The skein algebra of a retract of a group

The skein algebra of a group is a functor of the group.  If `Γ` is a retract of `Γ'`, that is,
`r ∘ i = id` for homomorphisms `i : Γ → Γ'` and `r : Γ' → Γ`, then the homomorphism of skein
algebras induced by `i` has the one induced by `r` as a left inverse.  Hence the skein algebra of
`Γ` is a subalgebra of the skein algebra of `Γ'`, and it is reduced when that one is.

* `CharacterVariety.GroupSkeinAlgebra.map_comp_map`, `map_id`: functoriality.
* `CharacterVariety.GroupSkeinAlgebra.map_injective_of_retract`: the map induced by a section is
  injective.
* `CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract`: reducedness passes to retracts.
-/

namespace CharacterVariety

namespace GroupSkeinAlgebra

variable {R : Type*} [CommRing R] {Γ Γ' Γ'' : Type*} [Group Γ] [Group Γ'] [Group Γ'']

/-- The homomorphisms of skein algebras induced by group homomorphisms compose. -/
theorem map_comp_map (g : Γ' →* Γ'') (f : Γ →* Γ') :
    (map (R := R) g).comp (map f) = map (g.comp f) := by
  ext a
  simp

/-- The identity of a group induces the identity of its skein algebra. -/
theorem map_id : map (R := R) (MonoidHom.id Γ) = AlgHom.id R (GroupSkeinAlgebra R Γ) := by
  ext a
  simp

/-- A retraction of groups induces a left inverse of the homomorphism of skein algebras induced
by its section. -/
theorem map_map_of_retract (i : Γ →* Γ') (r : Γ' →* Γ) (h : ∀ a, r (i a) = a)
    (x : GroupSkeinAlgebra R Γ) : map r (map i x) = x := by
  have hri : r.comp i = MonoidHom.id Γ := MonoidHom.ext h
  have := congrArg (fun φ : GroupSkeinAlgebra R Γ →ₐ[R] GroupSkeinAlgebra R Γ => φ x)
    (map_comp_map (R := R) r i)
  simpa [hri, map_id] using this

/-- The homomorphism of skein algebras induced by a section of a retraction of groups is
injective. -/
theorem map_injective_of_retract (i : Γ →* Γ') (r : Γ' →* Γ) (h : ∀ a, r (i a) = a) :
    Function.Injective (map (R := R) i) :=
  Function.LeftInverse.injective (map_map_of_retract i r h)

/-- Reducedness of the skein algebra passes to retracts. -/
theorem isReduced_of_retract (i : Γ →* Γ') (r : Γ' →* Γ) (h : ∀ a, r (i a) = a)
    (hΓ' : IsReduced (GroupSkeinAlgebra R Γ')) : IsReduced (GroupSkeinAlgebra R Γ) :=
  isReduced_of_injective (map (R := R) i) (map_injective_of_retract i r h)

end GroupSkeinAlgebra

end CharacterVariety
