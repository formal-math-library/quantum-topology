/-
The additive graded 2-category `U` of Khovanov and Lauda for a root datum.
-/
import Canon.KacMoody.KhovanovLaudaRelations
import Canon.Lemmas.Bicategory.ShiftedMatLinear
import Canon.Lemmas.KacMoody.KhovanovLaudaGraded

/-!
# The 2-category `U` of Khovanov and Lauda

Khovanov and Lauda attach to a root datum of type `(I, ·)` an additive `k`-linear 2-category
`U` that categorifies the idempotented quantum group. Its objects are the weights. Its
1-morphisms are the formal finite direct sums of the shifted symbols `E_i 1_λ{t}`, where `i` is
a signed sequence and `t` an integer. Its 2-morphisms from `E_i 1_λ{t}` to `E_j 1_λ{t'}` are the
`k`-linear combinations of string diagrams of degree `t - t'`, modulo the relations of Khovanov
and Lauda; between direct sums they are matrices.

* `KacMoody.KhovanovLaudaTwoCategory k C α h hα`: the 2-category `U`.

It is built in three steps from notions of the library. The relations are
`KacMoody.khovanovLaudaRel`; the strict 2-category that they present has the signed sequences
as 1-morphisms and all classes of combinations of diagrams as 2-morphisms, and it is graded by
the degrees of the generating diagrams. `CategoryTheory.Bicategory.Shifted` then gives the
shifted 1-morphisms with the 2-morphisms of degree `t - t'`, and
`CategoryTheory.Bicategory.LocalMat` gives the formal finite direct sums with matrices.

## Conventions

As in `Canon/KacMoody/TwoCategory.lean`, a signed sequence is a word in the letters
`E_i = (1, i)` and `F_i = (-1, i)`; the word `[l₁, …, lₙ]` with source `λ` is the 1-morphism
`l₁ ⋯ lₙ 1_λ`, whose last letter acts first, and `E_i` adds the simple root `α i` while `F_i`
subtracts it. The composite `f ≫ g` is first `f` and then `g`.
-/

universe u v w

open CategoryTheory Bicategory PresentedBicategory QuantumGroup

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The strict `k`-linear 2-category of the diagrams of Khovanov and Lauda with all their
degrees: the objects are the weights, the 1-morphisms from `λ` to `λ'` are the signed sequences
that carry `λ` to `λ'`, and the 2-morphisms are the `k`-linear combinations of diagrams modulo
the relations `KacMoody.khovanovLaudaRel`. -/
abbrev KhovanovLaudaTwoCategory.Diagrams (k : Type w) [CommRing k] (C : CartanDatum I)
    (α : I → X) (h : I → X →+ ℤ) : Type v :=
  PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (khovanovLaudaRel k α h C)

variable (k : Type w) [CommRing k] (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)

/-- The degrees of the generating diagrams of Khovanov and Lauda, with `i · j = d_i a_ij`: a dot
on `E_i` has degree `i · i = 2 d_i`, a crossing of `E_i` and `E_j` has degree
`-(i · j) = -d_i a_ij`, the cup `η_{i,λ} : 1_λ ⇒ F_i E_i 1_λ` and the cap
`ε'_{i,λ} : F_i E_i 1_λ ⇒ 1_λ` have degree `c_{+i,λ} = d_i (1 + ⟨h_i, λ⟩)`, and the cap
`ε_{i,λ} : E_i F_i 1_λ ⇒ 1_λ` and the cup `η'_{i,λ} : 1_λ ⇒ E_i F_i 1_λ` have degree
`c_{-i,λ} = d_i (1 - ⟨h_i, λ⟩)`. -/
def KhovanovLaudaTwoCategory.degree : Gen I X (LeftGen I X) → ℤ :=
  Gen.deg C h (leftDeg C h)

/-- The grading of the 2-category of diagrams of Khovanov and Lauda, for a root datum: the
degree of a diagram is the sum of the degrees `KacMoody.KhovanovLaudaTwoCategory.degree` of its
generators, and a 2-morphism is homogeneous of degree `n` when it is the class of a `k`-linear
combination of diagrams of degree `n`. The relations are homogeneous. -/
@[instance_reducible]
def KhovanovLaudaTwoCategory.diagramGrading (hα : ∀ i j, h i (α j) = C.cartan i j) :
    Grading (KhovanovLaudaTwoCategory.Diagrams k C α h) :=
  PresentedBicategory.grading (KhovanovLaudaTwoCategory.degree C h) fun lam x y _ hρ _ =>
    KLGraded.khovanovLaudaRel_homogeneous k α h C hα lam x y hρ

/-- The 2-category `U` of Khovanov and Lauda for a root datum of type `(I, ·)`: the Cartan
datum `C`, the weights `X`, the simple roots `α i` and the pairings `h i` with the simple
coroots, with `⟨h_i, α_j⟩ = a_ij`. It is an additive `k`-linear 2-category.

* The objects are the weights `λ`.
* A 1-morphism from `λ` to `λ'` is a formal finite direct sum of shifted 1-morphisms
  `E_i 1_λ{t}`: a family, indexed by a finite type, of pairs of a signed sequence `i` that
  carries `λ` to `λ'` and an integer `t`, the grading shift. The identity 1-morphism of `λ` is
  the empty sequence with shift `0`. The composite of two families is the family of the
  composites of their members, and the composite of two shifted sequences is the juxtaposition
  of the sequences with the sum of the shifts.
* A 2-morphism from `E_i 1_λ{t}` to `E_j 1_λ{t'}` is a `k`-linear combination of diagrams from
  `i` to `j`, modulo the relations `KacMoody.khovanovLaudaRel` of Khovanov and Lauda, that is
  homogeneous of degree `t - t'`. A 2-morphism between two direct sums is a matrix of such
  2-morphisms between the summands, and 2-morphisms are composed as matrices.

The diagrams are the vertical and horizontal composites of identities, of degree `0`, and of
the generating 2-morphisms: for each weight `λ` a dot on the upward strand `E_i 1_λ`, of degree
`i · i`; a crossing of the upward strands `E_i E_j 1_λ`, of degree `-(i · j)`; and the cups and
caps `1_λ ⇒ F_i E_i 1_λ` and `F_i E_i 1_λ ⇒ 1_λ`, of degree `c_{+i,λ} = d_i (1 + ⟨h_i, λ⟩)`,
and `1_λ ⇒ E_i F_i 1_λ` and `E_i F_i 1_λ ⇒ 1_λ`, of degree `c_{-i,λ} = d_i (1 - ⟨h_i, λ⟩)`, where
`d_i = (i · i) / 2`. The degree of a diagram is the sum of the degrees of its generators.

The value is the type of the objects bundled with its structure: the 2-category, the additive
group and `k`-module structures on the 2-morphisms for which vertical composition is
`k`-bilinear, the finite direct sums in every category of 1-morphisms, and the `k`-bilinearity
of horizontal composition. It is the additive completion `CategoryTheory.Bicategory.LocalMat`
of the bicategory `CategoryTheory.Bicategory.Shifted` of shifted 1-morphisms of the 2-category
of diagrams. The 2-category structure is a bicategory in the sense of Mathlib: the composition
of signed sequences is strictly associative and unital, and that of formal direct sums is so
up to the isomorphisms that reindex the summands.

See more: khovanov-lauda-iii p.20
See more: khovanov-lauda-iii p.21
See more: khovanov-lauda-iii p.20
See more: khovanov-lauda-iii p.21
Convention: `k` is any commutative ring; a root datum is `α`, `h` with `⟨h_i, α_j⟩ = a_ij`, on any abelian group of weights. The word `l₁, …, lₙ` is `l₁ ⋯ lₙ 1_λ`, last letter acting first; `f ≫ g` is first `f`. Direct sums are finite families, composed up to reindexing isomorphisms: a bicategory. -/
noncomputable def KhovanovLaudaTwoCategory (hα : ∀ i j, h i (α j) = C.cartan i j) :
    Bundled fun B : Type v => (_ : Bicategory.{max u v w, max 1 u} B) ×'
      (_ : ∀ a b : B, Preadditive (a ⟶ b)) ×' (_ : ∀ a b : B, Linear k (a ⟶ b)) ×'
      (_ : ∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)) ×'
      ((∀ {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
          f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
        ∀ {a b c : B} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
          (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g) :=
  letI := KhovanovLaudaTwoCategory.diagramGrading k C α h hα
  haveI := Shifted.whiskeringAdditive (B := KhovanovLaudaTwoCategory.Diagrams k C α h)
  letI := Shifted.homLinear (B := KhovanovLaudaTwoCategory.Diagrams k C α h) (k := k)
    fun r _ hx => Submodule.smul_mem _ r hx
  ⟨LocalMatObj (Shifted (KhovanovLaudaTwoCategory.Diagrams k C α h)), LocalMat,
    LocalMat.preadditive, LocalMat.homLinear, LocalMat.hasFiniteBiproducts,
    Shifted.localMat_whiskerLeft_smul_add (fun r _ hx => Submodule.smul_mem _ r hx)
      (fun f _ _ r η => by
        simpa [Bicategory.whiskerLeft_zero] using
          PresentedBicategory.whiskerLeft_smul_add f r η 0),
    Shifted.localMat_smul_add_whiskerRight (fun r _ hx => Submodule.smul_mem _ r hx)
      (fun r η g => by
        simpa [Bicategory.zero_whiskerRight] using
          PresentedBicategory.smul_add_whiskerRight r η 0 g)⟩

namespace KhovanovLaudaTwoCategory

variable (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The 2-category structure of `U`: 1-morphisms are formal finite direct sums of shifted
signed sequences, composed by composing the summands, and 2-morphisms are matrices of classes
of combinations of diagrams of the degree given by the shifts. -/
noncomputable instance bicategory : Bicategory (KhovanovLaudaTwoCategory k C α h hα) :=
  (KhovanovLaudaTwoCategory k C α h hα).str.1

/-- The additive structure of `U`: matrices of 2-morphisms are added entry by entry. -/
noncomputable instance homPreadditive (a b : KhovanovLaudaTwoCategory k C α h hα) :
    Preadditive (a ⟶ b) :=
  (KhovanovLaudaTwoCategory k C α h hα).str.2.1 a b

/-- The `k`-linear structure of `U`: a scalar multiplies every entry of a matrix. -/
noncomputable instance homLinear (a b : KhovanovLaudaTwoCategory k C α h hα) : Linear k (a ⟶ b) :=
  (KhovanovLaudaTwoCategory k C α h hα).str.2.2.1 a b

/-- Every category of 1-morphisms of `U` has finite direct sums. -/
instance hasFiniteBiproducts (a b : KhovanovLaudaTwoCategory k C α h hα) :
    Limits.HasFiniteBiproducts (a ⟶ b) :=
  (KhovanovLaudaTwoCategory k C α h hα).str.2.2.2.1 a b

/-- The weight `λ` as an object of `U`; every object of `U` is of this form for a unique
weight. -/
def obj (lam : X) : KhovanovLaudaTwoCategory k C α h hα :=
  (⟨PresentedBicategory.mk lam⟩ : Shifted (Diagrams k C α h))

/-- The 1-morphism `E_x 1_λ{t}` of `U` from `λ` to `μ`, for a signed sequence `x` that carries
`λ` to `μ` and a grading shift `t`: the direct sum with the single summand `x` with shift
`t`. -/
noncomputable def ofSequence (x : List (Letter I)) (t : ℤ) (lam mu : X)
    (hx : wordAct (act α) x lam = mu) : obj k C α h hα lam ⟶ obj k C α h hα mu :=
  letI := diagramGrading k C α h hα
  (Mat_.embedding _).obj
    (Shifted.shift (homMk x hx : (PresentedBicategory.mk lam : Diagrams k C α h) ⟶ mk mu) t)

/-- The class of a combination of diagrams that is homogeneous of degree `n` is a 2-morphism of
degree `n` of the 2-category of diagrams. -/
theorem cell_mem_deg {lam mu : X} {x y : List (Letter I)}
    (hx : wordAct (act α) x lam = mu) (hy : wordAct (act α) y lam = mu) {n : ℤ}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd : m ∈ PreCell.homogeneousPart k (degree C h) n) :
    cell (homMk x hx : (PresentedBicategory.mk lam : Diagrams k C α h) ⟶ mk mu) (homMk y hy)
        m hm ∈ (diagramGrading k C α h hα).deg (homMk x hx) (homMk y hy) n :=
  (mem_grading_deg_iff (degree C h) _).2 ⟨m, hm, hd, rfl⟩

/-- The 2-morphism of `U` from `E_x 1_λ{t}` to `E_y 1_λ{t'}` given by a `k`-linear combination
`m` of diagrams from `x` to `y` over `λ` that is homogeneous of degree `t - t'`: the class of
`m` modulo the relations. -/
noncomputable def ofDiagram {lam mu : X} {x y : List (Letter I)}
    (hx : wordAct (act α) x lam = mu) (hy : wordAct (act α) y lam = mu) (t t' : ℤ)
    (m : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hd : m ∈ PreCell.homogeneousPart k (degree C h) (t - t')) :
    ofSequence k C α h hα x t lam mu hx ⟶ ofSequence k C α h hα y t' lam mu hy :=
  fun _ _ => ⟨cell (homMk x hx) (homMk y hy) m hm, cell_mem_deg k C α h hα hx hy hm hd⟩

end KhovanovLaudaTwoCategory

end KacMoody
