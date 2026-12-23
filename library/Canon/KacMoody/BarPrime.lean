/-
The generators and relations of Rouquier's 2-category `Ā′`: the 2-Kac–Moody algebra with a second
adjunction, cut down by the candidate unit and counit and by the double dual.
-/
import Canon.KacMoody.TwoCategory

/-!
# The relations of Rouquier's 2-category `Ā′`

Rouquier's 2-Kac–Moody algebra `KacMoody.A` has, for every index `s`, a 1-morphism `F_s` that is
right adjoint to `E_s`, with unit `η_s : 1 → F_s E_s` and counit `ε_s : E_s F_s → 1`. Section
4.1.5 of *2-Kac–Moody algebras* adds a second adjunction, in which `F_s` is also left adjoint to
`E_s`, with unit `η^l_s : 1 → E_s F_s` and counit `ε^l_s : F_s E_s → 1`, and then imposes three
families of relations:

* `ε^l_s = ε̃_s`, the candidate counit of section 4.1.4 (this gives the 2-category `𝔄′`);
* `η^l_s 1_λ = η̂_{s,λ}`, the candidate unit;
* `(f^∨)^∨ = f` for every 2-morphism `f`, where `f^∨` is the mate of `f` for the right adjoints
  of the words in the `E_s` and `F_s`.

The 2-category itself is not declared. This file has its generators, which are those of
`KacMoody.A` together with `η^l` and `ε^l`, and the relations that it adds to those of `KacMoody.A`:
`KacMoody.leftDualRel` (the second adjunction), `KacMoody.primeRel` (`ε^l = ε̃`) and
`KacMoody.barRel` (`η^l = η̂` and the double dual).

The candidate unit and counit are written with the entries `ψ`, `φ_n`, `χ_n` of the inverses of
the maps `ρ_{s,λ}`, which are generators of `KacMoody.A`: `KacMoody.unitHat` and
`KacMoody.counitTilde` are their diagrams. The right adjoint of a word is the word of the
opposite letters in the opposite order (`KacMoody.dualWord`); its unit and counit
(`KacMoody.unitCell`, `KacMoody.counitCell`) are built letter by letter from `η_s`, `ε_s` on the
letters `E_s` and from `η^l_s`, `ε^l_s` on the letters `F_s`.
-/

universe u v w w' w''

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Generators

/-- A generator with its further generators renamed along `f`: dots, crossings, units and
counits are kept. -/
def Gen.mapEx {Ex : Type w'} {Ex' : Type w''} (f : Ex → Ex') : Gen I X Ex → Gen I X Ex' :=
  Sum.map id (Sum.map id (Sum.map id (Sum.map id f)))

/-- A span of diagrams with the further generators renamed along `f` in every layer. -/
def mapEx (k : Type w) [CommRing k] {Ex : Type w'} {Ex' : Type w''} (f : Ex → Ex') :
    PreCell k (Letter I) (Gen I X Ex) →ₐ[k] PreCell k (Letter I) (Gen I X Ex') :=
  FreeAlgebra.lift k fun l => FreeAlgebra.ι k (l.1, Gen.mapEx f l.2.1, l.2.2)

variable (h : I → X →+ ℤ)

/-- The further generators of `Ā′`: the entries `ψ`, `φ_n`, `χ_n` of the inverses of the maps
`σ_ij` and `ρ_{i,λ}`, as in Rouquier's 2-category `KacMoody.A` (left summand), and the unit
`η^l_{i,λ}` from `1_λ` to `E_i F_i 1_λ` and the counit `ε^l_{i,λ}` from `F_i E_i 1_λ` to `1_λ`
of the second adjunction (right summand). -/
abbrev BarGen : Type (max u v) := InvGen h ⊕ LeftGen I X

/-- The weight of the region on the right of a further generator of `Ā′`. -/
def barReg : BarGen h → X := Sum.elim (invReg h) leftReg

/-- The word at which a further generator of `Ā′` starts. -/
def barDom : BarGen h → List (Letter I) := Sum.elim (invDom h) leftDom

/-- The word at which a further generator of `Ā′` ends. -/
def barCod : BarGen h → List (Letter I) := Sum.elim (invCod h) leftCod

/-- The unit `η^l_{i,λ}` of the second adjunction, from `1_λ` to `E_i F_i 1_λ`, as a generator
of `Ā′`. -/
def Gen.unitL (i : I) (lam : X) : Gen I X (BarGen h) := Gen.mapEx Sum.inr (Gen.lunit i lam)

/-- The counit `ε^l_{i,λ}` of the second adjunction, from `F_i E_i 1_λ` to `1_λ`, as a generator
of `Ā′`. -/
def Gen.counitL (i : I) (lam : X) : Gen I X (BarGen h) := Gen.mapEx Sum.inr (Gen.lcounit i lam)

end Generators

section Candidates

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)

/-- The diagram of the candidate unit `η̂_{s,λ}`, from `1_λ` to `E_s F_s 1_λ`, in the generators
of Rouquier's 2-category, with `n = ⟨h_s, λ⟩`. For `n > 0` it is `(-1)^{n+1} φ_{n-1}`, the
2-morphism that `ρ_{s,λ}` carries to the tuple with the entry `(-1)^{n+1}` in the last copy of
`1_λ` and zero elsewhere. For `n ≤ 0` it is `(-1)^n` times the unit `η_s` followed by `-n` dots
on the strand `E_s` and by `ψ`, the 2-morphism that `σ_ss` carries to the class of
`(-1)^n (F_s x_s^{-n}) ∘ η_s`. -/
def unitHat (lam : X) (s : I) : PreCell k (Letter I) (Gen I X (InvGen h)) :=
  if hn : 0 < h s lam then
    (-1 : k) ^ ((h s lam).toNat + 1) • phi k h lam s ⟨(h s lam).toNat - 1, by omega⟩
  else
    (-1 : k) ^ (-h s lam).toNat •
      (gen k α lam [] (Gen.unit s) [] *
        gen k α lam [(-1, s)] (Gen.dot s) [] ^ (-h s lam).toNat * psi k h lam s s)

/-- The diagram of the candidate counit `ε̃_{s,λ}`, from `F_s E_s 1_λ` to `1_λ`, in the
generators of Rouquier's 2-category, with `n = ⟨h_s, λ⟩`. For `n < 0` it is
`(-1)^{n+1} χ_{-n-1}`, the 2-morphism whose composite with `ρ_{s,λ}` is the tuple with the entry
`(-1)^{n+1}` on the last copy of `1_λ` and zero elsewhere. For `n ≥ 0` it is `(-1)^{n+1}` times
`ψ` followed by `n` dots on the strand `E_s` and by the counit `ε_s`, the 2-morphism whose
composite with `σ_ss` is the class of `(-1)^{n+1} ε_s ∘ (x_s^n F_s)`. -/
def counitTilde (lam : X) (s : I) : PreCell k (Letter I) (Gen I X (InvGen h)) :=
  if hn : h s lam < 0 then
    (-1 : k) ^ ((-h s lam).toNat + 1) • chi k h lam s ⟨(-h s lam).toNat - 1, by omega⟩
  else
    (-1 : k) ^ ((h s lam).toNat + 1) •
      (psi k h lam s s * gen k α lam [] (Gen.dot s) [(-1, s)] ^ (h s lam).toNat *
        gen k α lam [] (Gen.counit s) [])

end Candidates

section Duals

/-- The opposite letter: `F_s` for `E_s` and `E_s` for `F_s`. -/
def dualLetter (l : Letter I) : Letter I := (-l.1, l.2)

/-- The word of the right adjoint `b^∨` of a word `b`: the opposite letters in the opposite
order, so that `(b' b'')^∨ = b''^∨ b'^∨`. -/
def dualWord (w : List (Letter I)) : List (Letter I) := (w.map dualLetter).reverse

variable (h : I → X →+ ℤ)

/-- The unit of the adjunction between a letter and the opposite letter, with the region `λ` on
its right: `η_{s,λ}` from `1_λ` to `F_s E_s 1_λ` for the letter `E_s`, and `η^l_{s,λ}` from `1_λ`
to `E_s F_s 1_λ` for the letter `F_s`. -/
def Gen.unitOf (l : Letter I) (lam : X) : Gen I X (BarGen h) :=
  if l.1 = 1 then Gen.unit l.2 lam else Gen.unitL h l.2 lam

/-- The counit of the adjunction between a letter and the opposite letter, with the region `μ`
on its right: `ε_{s,μ}` from `E_s F_s 1_μ` to `1_μ` for the letter `E_s`, and `ε^l_{s,μ}` from
`F_s E_s 1_μ` to `1_μ` for the letter `F_s`. -/
def Gen.counitOf (l : Letter I) (mu : X) : Gen I X (BarGen h) :=
  if l.1 = 1 then Gen.counit l.2 mu else Gen.counitL h l.2 mu

variable (k : Type w) [CommRing k] (α : I → X)

/-- The unit `η_b` of a word `b` with source `λ`, a diagram from the empty word to `b^∨ b`: for
`b = l b''` it is `η_{b''}` followed by the unit of the letter `l` between `b''^∨` and `b''`. -/
def unitCell (lam : X) : List (Letter I) → PreCell k (Letter I) (Gen I X (BarGen h))
  | [] => 1
  | l :: w => unitCell lam w * gen k α lam (dualWord w) (Gen.unitOf h l) w

/-- The counit `ε_b` of a word `b` with target `μ`, a diagram from `b b^∨` to the empty word: for
`b = l b''` it is `ε_{b''}` between `l` and the opposite letter, followed by the counit of `l`. -/
def counitCell (mu : X) : List (Letter I) → PreCell k (Letter I) (Gen I X (BarGen h))
  | [] => 1
  | l :: w =>
      whisk k [l] [dualLetter l] (counitCell (act α (dualLetter l) mu) w) *
        gen k α mu [] (Gen.counitOf h l) []

/-- The mate `f^∨` of a span `f` of diagrams from the word `x` to the word `y`, both from `λ` to
`μ`: the span `(x^∨ ε_y) ∘ (x^∨ f y^∨) ∘ (η_x y^∨)` of diagrams from `y^∨` to `x^∨`, seen from
`μ`. -/
def dualCell (lam mu : X) (x y : List (Letter I))
    (f : PreCell k (Letter I) (Gen I X (BarGen h))) : PreCell k (Letter I) (Gen I X (BarGen h)) :=
  whisk k [] (dualWord y) (unitCell h k α lam x) * whisk k (dualWord x) (dualWord y) f *
    whisk k (dualWord x) [] (counitCell h k α mu y)

/-- The double mate `(f^∨)^∨` of a span `f` of diagrams from the word `x` to the word `y` seen
from `λ`: again a span of diagrams from `x` to `y`. -/
def doubleDual (lam : X) (x y : List (Letter I))
    (f : PreCell k (Letter I) (Gen I X (BarGen h))) : PreCell k (Letter I) (Gen I X (BarGen h)) :=
  dualCell h k α (wordAct (act α) x lam) lam (dualWord y) (dualWord x)
    (dualCell h k α lam (wordAct (act α) x lam) x y f)

end Duals

section Relations

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)

/-- The relations of the second adjunction, over the base weight `lam`, which make `F_i` left
adjoint to `E_i` with unit `η^l` and counit `ε^l`; each member `ρ` stands for `ρ = 0`:
`(η^l E_i) ; (E_i ε^l) = 1` on `E_i 1_λ` and `(F_i η^l) ; (ε^l F_i) = 1` on `F_i 1_λ`. -/
def leftDualRel (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (BarGen h))) :=
  {ρ |
    (∃ i, x = [(1, i)] ∧ y = [(1, i)] ∧
      ρ = gen k α lam [] (Gen.unitL h i) [(1, i)] * gen k α lam [(1, i)] (Gen.counitL h i) [] -
        1) ∨
    (∃ i, x = [(-1, i)] ∧ y = [(-1, i)] ∧
      ρ = gen k α lam [(-1, i)] (Gen.unitL h i) [] * gen k α lam [] (Gen.counitL h i) [(-1, i)] -
        1)}

/-- The relation `ε^l_i = ε̃_i` over the base weight `lam`: the counit of the second adjunction
is the candidate counit `KacMoody.counitTilde`. -/
def primeRel (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (BarGen h))) :=
  {ρ | ∃ i, x = [(-1, i), (1, i)] ∧ y = [] ∧
    ρ = gen k α lam [] (Gen.counitL h i) [] - mapEx k Sum.inl (counitTilde k α h lam i)}

/-- The two last families of relations of `Ā′` over the base weight `lam`: the unit of the
second adjunction is the candidate unit, `η^l_i 1_λ = η̂_{i,λ}` (`KacMoody.unitHat`), and every
span `f` of diagrams between two words is its double mate, `(f^∨)^∨ = f`
(`KacMoody.doubleDual`). -/
def barRel (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (BarGen h))) :=
  {ρ |
    (∃ i, x = [] ∧ y = [(1, i), (-1, i)] ∧
      ρ = gen k α lam [] (Gen.unitL h i) [] - mapEx k Sum.inl (unitHat k α h lam i)) ∨
    (∃ f ∈ cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h))
        lam x y, ρ = doubleDual h k α lam x y f - f)}

end Relations

end KacMoody
