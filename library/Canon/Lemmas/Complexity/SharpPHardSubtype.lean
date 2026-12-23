import Canon.Complexity.Counting

/-!
# Hardness on a class of instances gives hardness on all instances

`Complexity.SharpPHard.of_subtype`: a function problem that is #P-hard when its instances are
restricted to those with a property is #P-hard on all instances, provided that the word of an
instance determines the word of its value. The oracle of the whole problem answers, on the
word of an instance with the property, with the word of the value of some instance with the
same word; by the hypothesis this is the word that the oracle of the restricted problem owes.
-/

namespace Complexity

/-- A problem that is #P-hard on the instances with a property `p` is #P-hard on all
instances, if the word of an instance determines the word of its value: an oracle for all
instances is an oracle for the instances with the property. -/
theorem SharpPHard.of_subtype {α β Γ Γ' : Type} {enc : α → List Γ} {out : β → List Γ'}
    {f : α → β} {p : α → Prop} (hf : ∀ a a', enc a = enc a' → out (f a) = out (f a'))
    (h : SharpPHard (fun x : {a // p a} => enc x.1) out fun x => f x.1) :
    SharpPHard enc out f := by
  intro g hg
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, P, hne, hfin, H⟩ := h g hg
  refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, P, hne, hfin, fun O hO a => H O (fun b => ?_) a⟩
  obtain ⟨b', hb', hO'⟩ := hO b.1
  exact ⟨b, rfl, hO'.trans (congrArg some (hf b' b.1 hb'))⟩

end Complexity
