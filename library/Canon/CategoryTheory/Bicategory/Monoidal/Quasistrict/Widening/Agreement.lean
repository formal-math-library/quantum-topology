import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict

universe u

namespace CategoryTheory.Bicategory.QuasistrictComputad₁

/-- The printed form of a quasistrict symmetric monoidal 1-computad, a set `G₁` with a source map
`s` and a target map `t` from `G₁` to the words `List G₀`, compared with the definition
`QuasistrictComputad₁` (a family `gen₁ a b` with the source first): the computad whose family
is the family of fibres `{g // s g = a ∧ t g = b}` has total space `Σ a b, gen₁ a b` in
bijection with `G₁`, and the bijection sends the first index to the source and the second to
the target.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.12.2, prose,
unnumbered (printed p. 160, pdf p. 186). -/
theorem exists_sigmaEquiv_of_sourceTarget {G₀ G₁ : Type u} (s t : G₁ → List G₀) :
    ∃ e : (Σ a b, (⟨G₀, fun a b => {g : G₁ // s g = a ∧ t g = b}⟩ :
        QuasistrictComputad₁.{u}).gen₁ a b) ≃ G₁,
      ∀ x, s (e x) = x.1 ∧ t (e x) = x.2.1 :=
  ⟨{ toFun := fun x => x.2.2.1
     invFun := fun g => ⟨s g, t g, g, rfl, rfl⟩
     left_inv := by
       rintro ⟨a, b, g, rfl, rfl⟩
       rfl
     right_inv := fun _ => rfl },
    fun x => x.2.2.2⟩

/-- The converse direction for the definition `QuasistrictComputad₁` against the printed form (a
set `G₁` with source and target maps to the words in `G₀`): every family `gen₁` arises from its
total space `Σ a b, gen₁ a b` with the two projections as source and target, since `gen₁ a b` is
in bijection with the fibre `{x // x.1 = a ∧ x.2.1 = b}` by `y ↦ ⟨a, b, y⟩`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.12.2, prose,
unnumbered (printed p. 160, pdf p. 186). -/
theorem exists_gen₁Equiv_fiber (G : QuasistrictComputad₁.{u}) (a b : List G.gen₀) :
    ∃ e : G.gen₁ a b ≃ {x : Σ a b, G.gen₁ a b // x.1 = a ∧ x.2.1 = b},
      ∀ y, (e y).1 = ⟨a, b, y⟩ :=
  ⟨{ toFun := fun y => ⟨⟨a, b, y⟩, rfl, rfl⟩
     invFun := fun x => by
       obtain ⟨⟨a', b', y⟩, h₁, h₂⟩ := x
       subst h₁ h₂
       exact y
     left_inv := fun _ => rfl
     right_inv := by
       rintro ⟨⟨a', b', y⟩, h₁, h₂⟩
       subst h₁ h₂
       rfl },
    fun _ => rfl⟩

/-- The printed form of a quasistrict symmetric monoidal 1-computad with one map
`(s, t) : G₁ → List G₀ × List G₀` (source first), compared with the definition
`QuasistrictComputad₁`: the computad whose family is the family of fibres
`{g // (s, t) g = (a, b)}` has total space `Σ a b, gen₁ a b` in bijection with `G₁` over the
base `List G₀ × List G₀`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.12.2, prose,
unnumbered (printed p. 160, pdf p. 186). -/
theorem exists_sigmaEquiv_of_pairMap {G₀ G₁ : Type u} (st : G₁ → List G₀ × List G₀) :
    ∃ e : (Σ a b, (⟨G₀, fun a b => {g : G₁ // st g = (a, b)}⟩ :
        QuasistrictComputad₁.{u}).gen₁ a b) ≃ G₁,
      ∀ x, st (e x) = (x.1, x.2.1) :=
  ⟨{ toFun := fun x => x.2.2.1
     invFun := fun g => ⟨(st g).1, (st g).2, g, rfl⟩
     left_inv := by
       rintro ⟨a, b, g, hg⟩
       have h₁ : (st g).1 = a := congrArg Prod.fst hg
       have h₂ : (st g).2 = b := congrArg Prod.snd hg
       subst h₁ h₂
       rfl
     right_inv := fun _ => rfl },
    fun x => x.2.2.2⟩

/-- The converse direction for the definition `QuasistrictComputad₁` against the printed form
with one map `(s, t) : G₁ → List G₀ × List G₀`: every family `gen₁` arises, up to bijection of
each `gen₁ a b`, from its total space `G₁ := Σ a b, gen₁ a b` with `(s, t) x = (x.1, x.2.1)`, as
the family of fibres `gen₁ a b ≃ {x // (s, t) x = (a, b)}` by `y ↦ ⟨a, b, y⟩`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.12.2, prose,
unnumbered (printed p. 160, pdf p. 186). -/
theorem exists_gen₁Equiv_pairFiber (G : QuasistrictComputad₁.{u}) (a b : List G.gen₀) :
    ∃ e : G.gen₁ a b ≃ {x : Σ a b, G.gen₁ a b // (x.1, x.2.1) = (a, b)},
      ∀ y, (e y).1 = ⟨a, b, y⟩ := by
  obtain ⟨e, he⟩ := exists_gen₁Equiv_fiber G a b
  exact ⟨e.trans (Equiv.subtypeEquivRight fun x =>
    (Prod.ext_iff (x := (x.1, x.2.1)) (y := (a, b))).symm), he⟩

end CategoryTheory.Bicategory.QuasistrictComputad₁
