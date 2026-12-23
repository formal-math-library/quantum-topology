/-
Curls against the double sideways crossing in a presented 2-category.
-/
import Canon.Bicategory.Presented

/-!
# Curls against the double sideways crossing

In a 2-category given by generators and relations (`Canon.Bicategory.Presented`), let `e` and
`f` be two words, with two cups `η` from the empty word to `f ++ e` and `η'` from the empty
word to `e ++ f` over the base object `a`.  Out of a span of diagrams `A` from `e ++ e ++ f` to
`e` and a span of diagrams `B` from `f ++ e ++ e` to `e` one forms

* the left curl `(e η') ; A` and the right curl `(η e) ; B`, two endomorphisms of `e`, and
* the sideways crossings `σ = (η e f) ; (f A)` from `e ++ f` to `f ++ e` and
  `σ' = (f e η') ; (B f)` back.

If the two curls are the scalars `s₁` and `s₂` modulo the relations, then the interchange law
gives `η' ; σ = s₁ η` and `η ; σ' = s₂ η'`
(`PresentedBicategory.mul_sub_smul_mem_ideal_of_curl`,
`PresentedBicategory.mul_sub_smul_mem_ideal_of_curl'`).  Hence a relation `1 + s σ ; σ' = 0`
forces `(1 + s s₁ s₂) η' = 0`, a relation `1 + s σ' ; σ = 0` forces `(1 + s s₁ s₂) η = 0`, and
with a cap that straightens the cup the same multiple of the identity of `e` vanishes
(`PresentedBicategory.smul_one_mem_ideal_of_curls`,
`PresentedBicategory.smul_one_mem_ideal_of_curls'`).  For the 2-category of Khovanov and Lauda
at a weight with `⟨h_i, λ⟩ = 0` the scalars are `s₁ = -c`, `s₂ = c⁻¹` and `s = 1`, so that the
coefficient is zero; with one of these signs reversed twice the identity of `E_i` is a relation.
-/

universe u₁ u₂ u₃ u₄

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

/-- The interchange of two cups: `η` followed by `η'` on its right is `η'` followed by `η` on
its left, modulo the relations. -/
theorem cup_mul_sub_cup_mul_mem_ideal {a : X} {e f : List L} {η η' : PreCell k L G}
    (hη : η ∈ cells k act reg dom cod a [] (f ++ e))
    (hη' : η' ∈ cells k act reg dom cod a [] (e ++ f)) :
    η * whisk k (f ++ e) [] η' - η' * whisk k [] (e ++ f) η ∈
      ideal k act reg dom cod R a [] (f ++ e ++ (e ++ f)) := by
  have h := exchange_mem_ideal (R := R) hη' (n := η) (p := []) (q := f ++ e) hη
  simpa only [whisk_nil, List.nil_append] using h

/-- A left curl under a sideways crossing: if the left curl `(e η') ; A` is the scalar `s`
modulo the relations, then the cup `η'` followed by the sideways crossing
`σ = (η e f) ; (f A)` is `s η`. -/
theorem mul_sub_smul_mem_ideal_of_curl {a : X} {e f : List L} {η η' A σ : PreCell k L G}
    (hη : η ∈ cells k act reg dom cod a [] (f ++ e))
    (hη' : η' ∈ cells k act reg dom cod a [] (e ++ f))
    (hA : A ∈ cells k act reg dom cod a (e ++ e ++ f) e)
    (hσ : σ = whisk k [] (e ++ f) η * whisk k f [] A) {s : k}
    (h : whisk k e [] η' * A - s • 1 ∈ ideal k act reg dom cod R a e e) :
    η' * σ - s • η ∈ ideal k act reg dom cod R a [] (f ++ e) := by
  have hWA : whisk k f [] A ∈ cells k act reg dom cod a (f ++ e ++ (e ++ f)) (f ++ e) := by
    have h := whisk_left_mem_cells f hA
    simpa only [List.append_assoc] using h
  have h1 := mul_mem_ideal_of_mem_cells (cup_mul_sub_cup_mul_mem_ideal (R := R) hη hη') hWA
  have h2 : whisk k f [] (whisk k e [] η' * A - s • 1) ∈
      ideal k act reg dom cod R a (f ++ e) (f ++ e) := by
    have h' := whisk_mem_ideal f [] (a := a) h
    simpa only [List.append_nil] using h'
  have h4 := sub_mem (mul_mem_ideal_of_mem_cells' hη h2) h1
  have e4 : η * whisk k f [] (whisk k e [] η' * A - s • 1) -
      (η * whisk k (f ++ e) [] η' - η' * whisk k [] (e ++ f) η) * whisk k f [] A =
      η' * σ - s • η := by
    rw [hσ, map_sub, map_mul, map_smul, map_one, whisk_whisk]
    simp only [List.append_nil, mul_sub, sub_mul, mul_smul_comm, mul_one, mul_assoc]
    abel
  rwa [e4] at h4

/-- A right curl under a sideways crossing: if the right curl `(η e) ; B` is the scalar `s`
modulo the relations, then the cup `η` followed by the sideways crossing
`σ' = (f e η') ; (B f)` is `s η'`. -/
theorem mul_sub_smul_mem_ideal_of_curl' {a : X} {e f : List L} {η η' B σ' : PreCell k L G}
    (hη : η ∈ cells k act reg dom cod a [] (f ++ e))
    (hη' : η' ∈ cells k act reg dom cod a [] (e ++ f))
    (hB : B ∈ cells k act reg dom cod (wordAct act f a) (f ++ e ++ e) e)
    (hσ' : σ' = whisk k (f ++ e) [] η' * whisk k [] f B) {s : k}
    (h : whisk k [] e η * B - s • 1 ∈ ideal k act reg dom cod R (wordAct act f a) e e) :
    η * σ' - s • η' ∈ ideal k act reg dom cod R a [] (e ++ f) := by
  have hWB : whisk k [] f B ∈ cells k act reg dom cod a (f ++ e ++ (e ++ f)) (e ++ f) := by
    have h := whisk_right_mem_cells f rfl hB
    simpa only [List.append_assoc] using h
  have h1 := mul_mem_ideal_of_mem_cells (cup_mul_sub_cup_mul_mem_ideal (R := R) hη hη') hWB
  have h2 : whisk k [] f (whisk k [] e η * B - s • 1) ∈
      ideal k act reg dom cod R a (e ++ f) (e ++ f) := by
    have h' := whisk_mem_ideal [] f (a := a) h
    simpa only [List.nil_append] using h'
  have h4 := add_mem (mul_mem_ideal_of_mem_cells' hη' h2) h1
  have e4 : η' * whisk k [] f (whisk k [] e η * B - s • 1) +
      (η * whisk k (f ++ e) [] η' - η' * whisk k [] (e ++ f) η) * whisk k [] f B =
      η * σ' - s • η' := by
    rw [hσ', map_sub, map_mul, map_smul, map_one, whisk_whisk]
    simp only [List.nil_append, mul_sub, sub_mul, mul_smul_comm, mul_one, mul_assoc]
    abel
  rwa [e4] at h4

/-- Two curls against the double sideways crossing `σ ; σ'`: let the left curl `(e η') ; A` be
the scalar `s₁` and the right curl `(η e) ; B` the scalar `s₂`, let the sideways crossings
`σ = (η e f) ; (f A)` and `σ' = (f e η') ; (B f)` satisfy `1 + s σ ; σ' = 0`, and let `Z`
straighten the cup `η'`, that is `(η' e) ; Z = 1`, all modulo the relations.  Then
`1 + s s₁ s₂` times the empty diagram of `e` is a relation. -/
theorem smul_one_mem_ideal_of_curls {a a' : X} {e f : List L} (ha : wordAct act e a' = a)
    {η η' A B σ σ' Z : PreCell k L G}
    (hη : η ∈ cells k act reg dom cod a [] (f ++ e))
    (hη' : η' ∈ cells k act reg dom cod a [] (e ++ f))
    (hA : A ∈ cells k act reg dom cod a (e ++ e ++ f) e)
    (hB : B ∈ cells k act reg dom cod (wordAct act f a) (f ++ e ++ e) e)
    (hZ : Z ∈ cells k act reg dom cod a' (e ++ f ++ e) e)
    (hσ : σ = whisk k [] (e ++ f) η * whisk k f [] A)
    (hσ' : σ' = whisk k (f ++ e) [] η' * whisk k [] f B) {s₁ s₂ s : k}
    (h₀ : whisk k [] e η' * Z - 1 ∈ ideal k act reg dom cod R a' e e)
    (h₁ : whisk k e [] η' * A - s₁ • 1 ∈ ideal k act reg dom cod R a e e)
    (h₂ : whisk k [] e η * B - s₂ • 1 ∈ ideal k act reg dom cod R (wordAct act f a) e e)
    (h₃ : 1 + s • (σ * σ') ∈ ideal k act reg dom cod R a (e ++ f) (e ++ f)) :
    (1 + s * s₁ * s₂) • (1 : PreCell k L G) ∈ ideal k act reg dom cod R a' e e := by
  subst ha
  have hσ'c : σ' ∈ cells k act reg dom cod (wordAct act e a') (f ++ e) (e ++ f) := by
    rw [hσ']
    have h := whisk_left_mem_cells (f ++ e) hη'
    have hWB := whisk_right_mem_cells (a := wordAct act e a') f rfl hB
    simp only [List.append_nil, List.append_assoc] at h hWB
    simpa only [List.append_assoc] using mul_mem_cells h hWB
  have hP := mul_sub_smul_mem_ideal_of_curl (R := R) hη hη' hA hσ h₁
  have hQ := mul_sub_smul_mem_ideal_of_curl' (R := R) hη hη' hB hσ' h₂
  have h7 := sub_mem (sub_mem (mul_mem_ideal_of_mem_cells' hη' h₃)
    (Submodule.smul_mem _ s (mul_mem_ideal_of_mem_cells hP hσ'c)))
    (Submodule.smul_mem _ (s * s₁) hQ)
  have e7 : η' * (1 + s • (σ * σ')) - s • ((η' * σ - s₁ • η) * σ') -
      (s * s₁) • (η * σ' - s₂ • η') = (1 + s * s₁ * s₂) • η' := by
    simp only [mul_add, mul_one, mul_smul_comm, sub_mul, smul_mul_assoc, smul_sub, smul_smul,
      add_smul, one_smul, mul_assoc]
    abel
  rw [e7] at h7
  have h1 := whisk_mem_ideal [] e (a := a') h7
  simp only [List.nil_append] at h1
  have h3 := sub_mem (mul_mem_ideal_of_mem_cells h1 hZ)
    (Submodule.smul_mem _ (1 + s * s₁ * s₂) h₀)
  have e3 : whisk k [] e ((1 + s * s₁ * s₂) • η') * Z -
      (1 + s * s₁ * s₂) • (whisk k [] e η' * Z - 1) =
      (1 + s * s₁ * s₂) • (1 : PreCell k L G) := by
    rw [map_smul, smul_mul_assoc, smul_sub]
    abel
  rwa [e3] at h3

/-- Two curls against the double sideways crossing `σ' ; σ`: let the left curl `(e η') ; A` be
the scalar `s₁` and the right curl `(η e) ; B` the scalar `s₂`, let the sideways crossings
`σ = (η e f) ; (f A)` and `σ' = (f e η') ; (B f)` satisfy `1 + s σ' ; σ = 0`, and let `Z`
straighten the cup `η`, that is `(e η) ; Z = 1`, all modulo the relations.  Then
`1 + s s₂ s₁` times the empty diagram of `e` is a relation. -/
theorem smul_one_mem_ideal_of_curls' {a : X} {e f : List L} (ha : wordAct act (e ++ f) a = a)
    {η η' A B σ σ' Z : PreCell k L G}
    (hη : η ∈ cells k act reg dom cod a [] (f ++ e))
    (hη' : η' ∈ cells k act reg dom cod a [] (e ++ f))
    (hA : A ∈ cells k act reg dom cod a (e ++ e ++ f) e)
    (hB : B ∈ cells k act reg dom cod (wordAct act f a) (f ++ e ++ e) e)
    (hZ : Z ∈ cells k act reg dom cod a (e ++ f ++ e) e)
    (hσ : σ = whisk k [] (e ++ f) η * whisk k f [] A)
    (hσ' : σ' = whisk k (f ++ e) [] η' * whisk k [] f B) {s₁ s₂ s : k}
    (h₀ : whisk k e [] η * Z - 1 ∈ ideal k act reg dom cod R a e e)
    (h₁ : whisk k e [] η' * A - s₁ • 1 ∈ ideal k act reg dom cod R a e e)
    (h₂ : whisk k [] e η * B - s₂ • 1 ∈ ideal k act reg dom cod R (wordAct act f a) e e)
    (h₃ : 1 + s • (σ' * σ) ∈ ideal k act reg dom cod R a (f ++ e) (f ++ e)) :
    (1 + s * s₂ * s₁) • (1 : PreCell k L G) ∈ ideal k act reg dom cod R a e e := by
  have hσc : σ ∈ cells k act reg dom cod a (e ++ f) (f ++ e) := by
    rw [hσ]
    have h := whisk_right_mem_cells (a := a) (e ++ f) ha hη
    have hWA := whisk_left_mem_cells f hA
    simp only [List.nil_append, List.append_assoc] at h hWA
    simpa only [List.append_assoc] using mul_mem_cells h hWA
  have hP := mul_sub_smul_mem_ideal_of_curl (R := R) hη hη' hA hσ h₁
  have hQ := mul_sub_smul_mem_ideal_of_curl' (R := R) hη hη' hB hσ' h₂
  have h7 := sub_mem (sub_mem (mul_mem_ideal_of_mem_cells' hη h₃)
    (Submodule.smul_mem _ s (mul_mem_ideal_of_mem_cells hQ hσc)))
    (Submodule.smul_mem _ (s * s₂) hP)
  have e7 : η * (1 + s • (σ' * σ)) - s • ((η * σ' - s₂ • η') * σ) -
      (s * s₂) • (η' * σ - s₁ • η) = (1 + s * s₂ * s₁) • η := by
    simp only [mul_add, mul_one, mul_smul_comm, sub_mul, smul_mul_assoc, smul_sub, smul_smul,
      add_smul, one_smul, mul_assoc]
    abel
  rw [e7] at h7
  have h1 : whisk k e [] ((1 + s * s₂ * s₁) • η) ∈
      ideal k act reg dom cod R a e (e ++ f ++ e) := by
    have h1 := whisk_mem_ideal e [] (a := a) h7
    simpa only [List.append_nil, List.append_assoc] using h1
  have h3 := sub_mem (mul_mem_ideal_of_mem_cells h1 hZ)
    (Submodule.smul_mem _ (1 + s * s₂ * s₁) h₀)
  have e3 : whisk k e [] ((1 + s * s₂ * s₁) • η) * Z -
      (1 + s * s₂ * s₁) • (whisk k e [] η * Z - 1) =
      (1 + s * s₂ * s₁) • (1 : PreCell k L G) := by
    rw [map_smul, smul_mul_assoc, smul_sub]
    abel
  rwa [e3] at h3

end PresentedBicategory
