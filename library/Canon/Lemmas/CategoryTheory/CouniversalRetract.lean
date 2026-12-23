import Mathlib.CategoryTheory.Retract

/-!
# Retracts from couniversal arrows

Let `T` be a functor and let `T z ⟶ s̄` be couniversal arrows for two objects `z`.  If arrows
`k ⟶ s̄` are bijective on the arrows out of the values of `T`, then a retract of the objects `k`
is one of the objects `z`.

## Main results

* `CategoryTheory.Retract.of_couniversal`
-/

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D) {s s' : C} {r r' k k' : D}

/-- **Objects with couniversal arrows to retracts are retracts**, also when the retract is seen only
by the arrows out of the values of the functor. -/
theorem Retract.of_couniversal (h : Retract k k') {θ : T.obj s ⟶ r} {θ' : T.obj s' ⟶ r'}
    (hθ : ∀ z, Function.Bijective fun f : z ⟶ s => T.map f ≫ θ)
    (hθ' : ∀ z, Function.Bijective fun f : z ⟶ s' => T.map f ≫ θ') {u : k ⟶ r} {u' : k' ⟶ r'}
    (hu : ∀ z, Function.Bijective fun f : T.obj z ⟶ k => f ≫ u)
    (hu' : ∀ z, Function.Bijective fun f : T.obj z ⟶ k' => f ≫ u') : Nonempty (Retract s s') := by
  obtain ⟨a, ha : a ≫ u = θ⟩ := (hu s).2 θ
  obtain ⟨a', ha' : a' ≫ u' = θ'⟩ := (hu' s').2 θ'
  obtain ⟨i, hi : T.map i ≫ θ' = a ≫ h.i ≫ u'⟩ := (hθ' s).2 _
  obtain ⟨p, hp : T.map p ≫ θ = a' ≫ h.r ≫ u⟩ := (hθ s').2 _
  have hi' : T.map i ≫ a' = a ≫ h.i := (hu' s).1 (by simp [ha', hi])
  refine ⟨⟨i, p, (hθ s).1 ?_⟩⟩
  simp [hp, reassoc_of% hi', ha]

end CategoryTheory
