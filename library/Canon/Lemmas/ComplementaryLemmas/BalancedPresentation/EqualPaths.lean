/-
Equality of 1-morphisms of a quasistrict symmetric monoidal 2-computad, from explicit
decompositions.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict

/-!
# Equal 1-morphisms from explicit decompositions

Two decompositions of 1-morphisms with the same generators in the same order are equal when their
permutations agree at each position, which can be decided for given words. They are equal as
1-morphisms also when the permutations differ by one that passes a generator. With these lemmas one
checks that given generating 2-morphisms can be composed.

## Main results

In the namespace `ComplementaryLemmas.Quasistrict`:

* `Path.nil_congr`, `Path.cons_congr`: equal decompositions.
* `Path.mk_cons_congr`: equal 1-morphisms.
* `Cell.exists_eq`: a 2-morphism as one between 1-morphisms that are equal to its ends.
-/

universe u

namespace ComplementaryLemmas.Quasistrict

open CategoryTheory.Bicategory QuasistrictComputad₁

namespace Path

variable {G : QuasistrictComputad₁.{u}} {a b u v s t : List G.gen₀}

theorem nil_congr {α α' : WordPerm a b} (h : ∀ i, α.toEquiv i = α'.toEquiv i) :
    (Path.nil α : G.Path a b) = Path.nil α' := by
  obtain ⟨e, he⟩ := α
  obtain ⟨e', he'⟩ := α'
  obtain rfl : e = e' := Equiv.ext h
  rfl

theorem cons_congr {α α' : WordPerm a (u ++ s)} {f : G.gen₁ s t} {p p' : G.Path (u ++ t) b}
    (h : ∀ i, α.toEquiv i = α'.toEquiv i) (hp : p = p') :
    Path.cons α f p = Path.cons α' f p' := by
  obtain ⟨e, he⟩ := α
  obtain ⟨e', he'⟩ := α'
  obtain rfl : e = e' := Equiv.ext h
  rw [hp]

/-- Two 1-morphisms are equal if their first permutations differ by a permutation `φ` of the letters
beside the first generator, and the rest makes up for it. -/
theorem mk_cons_congr {α : WordPerm a (u ++ s)} {α' : WordPerm a (v ++ s)} {f : G.gen₁ s t}
    {p : G.Path (u ++ t) b} {p' : G.Path (v ++ t) b} (φ : WordPerm u v)
    (h : ∀ i, (α.comp (φ.tensor (.id s))).toEquiv i = α'.toEquiv i)
    (hp : p = p'.precomp (φ.tensor (.id t))) :
    (Quot.mk _ (Path.cons α f p) : G.Hom₁ a b) = Quot.mk _ (Path.cons α' f p') := by
  subst hp
  exact (Quot.sound (.slide α f φ p')).trans (congrArg _ (cons_congr h rfl))

/-- Two 1-morphisms with one and the same generator, whose permutations agree. -/
theorem mk_congr₁ {α α' : WordPerm a (u ++ s)} {f : G.gen₁ s t} {β β' : WordPerm (u ++ t) b}
    (hα : ∀ i, α.toEquiv i = α'.toEquiv i := by decide)
    (hβ : ∀ i, β.toEquiv i = β'.toEquiv i := by decide) :
    (Quot.mk _ (Path.cons α f (.nil β)) : G.Hom₁ a b) = Quot.mk _ (Path.cons α' f (.nil β')) :=
  congrArg _ (cons_congr hα (nil_congr hβ))

/-- Two 1-morphisms with the same two generators, whose permutations agree. -/
theorem mk_congr₂ {v' s' t' : List G.gen₀} {α α' : WordPerm a (u ++ s)} {f : G.gen₁ s t}
    {β β' : WordPerm (u ++ t) (v' ++ s')} {g : G.gen₁ s' t'} {γ γ' : WordPerm (v' ++ t') b}
    (hα : ∀ i, α.toEquiv i = α'.toEquiv i := by decide)
    (hβ : ∀ i, β.toEquiv i = β'.toEquiv i := by decide)
    (hγ : ∀ i, γ.toEquiv i = γ'.toEquiv i := by decide) :
    (Quot.mk _ (Path.cons α f (.cons β g (.nil γ))) : G.Hom₁ a b) =
      Quot.mk _ (Path.cons α' f (.cons β' g (.nil γ'))) :=
  congrArg _ (cons_congr hα (cons_congr hβ (nil_congr hγ)))

/-- Two 1-morphisms with the same three generators, whose permutations agree. -/
theorem mk_congr₃ {v' s' t' v'' s'' t'' : List G.gen₀} {α α' : WordPerm a (u ++ s)}
    {f : G.gen₁ s t} {β β' : WordPerm (u ++ t) (v' ++ s')} {g : G.gen₁ s' t'}
    {γ γ' : WordPerm (v' ++ t') (v'' ++ s'')} {h : G.gen₁ s'' t''} {δ δ' : WordPerm (v'' ++ t'') b}
    (hα : ∀ i, α.toEquiv i = α'.toEquiv i := by decide)
    (hβ : ∀ i, β.toEquiv i = β'.toEquiv i := by decide)
    (hγ : ∀ i, γ.toEquiv i = γ'.toEquiv i := by decide)
    (hδ : ∀ i, δ.toEquiv i = δ'.toEquiv i := by decide) :
    (Quot.mk _ (Path.cons α f (.cons β g (.cons γ h (.nil δ)))) : G.Hom₁ a b) =
      Quot.mk _ (Path.cons α' f (.cons β' g (.cons γ' h (.nil δ')))) :=
  congrArg _ (cons_congr hα (cons_congr hβ (cons_congr hγ (nil_congr hδ))))

end Path

namespace Cell

variable {P : QuasistrictComputad₂.{u}} {a b : List P.gen₀} {f g f' g' : P.Hom₁ a b}

/-- The 1-morphism from which a composite of generating 2-morphisms goes. -/
def source (_ : P.Cell₂ f g) : P.Hom₁ a b := f

/-- The 1-morphism to which a composite of generating 2-morphisms goes. -/
def target (_ : P.Cell₂ f g) : P.Hom₁ a b := g

/-- A composite of generating 2-morphisms is one between any 1-morphisms that are equal to its
source and to its target. -/
theorem exists_eq (y : P.Cell₂ f' g') (hf : f = source y) (hg : g = target y) :
    ∃ x : P.Cell₂ f g, (⟨f, g, x⟩ : Σ f g, P.Cell₂ f g) = ⟨f', g', y⟩ := by
  subst hf hg
  exact ⟨y, rfl⟩

end Cell

end ComplementaryLemmas.Quasistrict
