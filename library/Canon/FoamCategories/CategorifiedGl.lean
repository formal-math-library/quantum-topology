/-
The categorified quantum group of `gl_m` with the signed scalars of Cautis and Lauda.
-/
import Canon.Lemmas.FoamCategories.ShiftedFormalSumsLinear
import Canon.FoamCategories.LinearTwoCategory
import Canon.KacMoody.Grading
import Canon.KacMoody.ShiftedLinear
import Canon.QuantumGroup.GlDatum

/-!
# The categorified quantum group of `gl_m`

The weights of `gl_m` are the tuples `λ : Fin m → ℤ`. The simple root `α i` is `e_i - e_{i+1}` and
the simple coroot takes `λ` to `λ_i - λ_{i+1}`. Cautis and Lauda build the categorified quantum
group from scalars `t i j`; Queffelec and Rose take `t i (i+1) = -1` and all others `1`, and let
the 2-category of `gl_m` be the sum over `N` of copies of the one of `sl_m`, the tuples with sum
`N` standing for the weights in the copy `N`.

* `FoamCat.glScalar k m`: these scalars.
* `FoamCat.glQ k m`: the matrix `Q` of the quiver Hecke relations with these scalars.
* `FoamCat.glBubble k m`: signs on the weights that change by `t i j` along `α j`.
* `FoamCat.CategorifiedGl.Diagrams k m`: the 2-category of all diagrams, with its grading.
* `FoamCat.CategorifiedGl k m`: the graded additive 2-category made of it.

The presentation is `KacMoody.U`, in which crossings are cyclic, mixed double crossings are
identities and bubbles of degree zero are the signs `glBubble`. Dividing the cup
`1_λ ⇒ E_i F_i 1_λ` by the sign at `λ` and multiplying the cap `F_i E_i 1_λ ⇒ 1_λ` by it gives
the normalisation of Cautis and Lauda, in which bubbles of degree zero are identities, crossings
are cyclic up to `t i j` and mixed double crossings are multiplication by those scalars.
-/

universe w

open CategoryTheory Bicategory KacMoody

noncomputable section

namespace FoamCat

variable (k : Type w) [CommRing k] (m : ℕ)

/-- The scalars `t i j` of the signed categorified quantum group of type `A_{m-1}`: `-1` if
`j = i + 1` and `1` otherwise. The node `i : Fin (m - 1)` stands between the coordinates `i` and
`i + 1`, counted from `0`. -/
def glScalar (i j : Fin (m - 1)) : kˣ :=
  if (j : ℕ) = i + 1 then -1 else 1

/-- The matrix `Q` of the quiver Hecke relations of the signed categorified quantum group of type
`A_{m-1}`, in the variables `u = X 0`, the dot on the strand `i`, and `v = X 1`, the dot on the
strand `j`: it is `0` for `i = j`, `t i j * u + t j i * v` for neighbouring nodes and the
constant `t i j` for nodes further apart. It is the matrix of the relations of Cautis and Lauda for
these scalars (`FoamCat.CautisLauda.fits_gl`).

See more: queffelec-rose-athfraksl-n-foam p.38
See more: queffelec-rose-athfraksl-n-foam p.33
Convention: nodes are numbered from `0`; the right side of the double crossing relation of `i ≠ j` is recorded as a polynomial in the two dots, with the scalars of `glScalar`; the entry `0` records that the double crossing of equal colours vanishes. -/
def glQ (i j : Fin (m - 1)) : MvPolynomial (Fin 2) k :=
  if i = j then 0
  else if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then
    MvPolynomial.C (glScalar k m i j : k) * MvPolynomial.X 0 +
      MvPolynomial.C (glScalar k m j i : k) * MvPolynomial.X 1
  else MvPolynomial.C (glScalar k m i j : k)

/-- The sign attached to a weight `λ` of `gl_m` and a node `i`: `-1` to the power
`λ_0 + ⋯ + λ_{i+1}`. Along the simple root `α j` it changes by the scalar `t i j`. It is the value
of a bubble of degree zero in `FoamCat.CategorifiedGl.Diagrams`; one cup divided and one cap
multiplied by it are those of Cautis and Lauda (`FoamCat.CategorifiedGl.cautisLauda_pieces`), with
which these bubbles are identities (`FoamCat.CategorifiedGl.cautisLauda_bubbles`).

See more: queffelec-rose-athfraksl-n-foam p.39
Convention: the value of a bubble of degree zero in the library's normalisation, one of the arbitrary scalars the source's footnote allows; dividing `η'` and multiplying `ε'` by it makes such bubbles identities. -/
def glBubble (lam : Fin m → ℤ) (i : Fin (m - 1)) : kˣ :=
  (-1) ^ ∑ a : Fin m with a.val ≤ (i : ℕ) + 1, lam a

variable {m}

/-- Along the simple root `α j` the exponent of `glBubble` at `i` grows by one if `j = i + 1`
and is unchanged otherwise. -/
theorem sum_root_le (i j : Fin (m - 1)) :
    ∑ a : Fin m with a.val ≤ (i : ℕ) + 1, (QuantumGroup.ReductiveDatum.gl m).root j a =
      if (j : ℕ) = i + 1 then 1 else 0 := by
  simp only [QuantumGroup.ReductiveDatum.gl, Pi.sub_apply, Finset.sum_sub_distrib,
    Finset.sum_pi_single', Finset.mem_filter_univ]
  split_ifs <;> omega

/-- Along the simple root `α j` the sign at `i` changes by the scalar `t i j`. -/
theorem glBubble_add_root (lam : Fin m → ℤ) (i j : Fin (m - 1)) :
    glBubble k m (lam + (QuantumGroup.ReductiveDatum.gl m).root j) i =
      glScalar k m i j * glBubble k m lam i := by
  simp only [glBubble, Pi.add_apply, Finset.sum_add_distrib, sum_root_le, zpow_add, glScalar]
  split_ifs <;> simp [mul_comm]

/-- The coefficient of `u ^ (-a i j)` in `Q i j` is `t i j`. -/
theorem coeff_glQ {i j : Fin (m - 1)} (hij : i ≠ j) :
    (glQ k m i j).coeff (Finsupp.single 0 (-(QuantumGroup.glCartan m).cartan i j).toNat) =
      (glScalar k m i j : k) := by
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    simp [Finsupp.single_eq_single_iff]
  rcases eq_or_ne (j : ℕ) (i + 1) with h | h
  · simp [glQ, hij, h, hne, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, MvPolynomial.coeff_X]
  rcases eq_or_ne (i : ℕ) (j + 1) with h' | h'
  · simp [glQ, hij, h', hne, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, MvPolynomial.coeff_X]
  · simp [glQ, hij, h, h', Ne.symm h, Ne.symm h', QuantumGroup.glCartan,
      QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A]

variable (m)

/-- The signs `glBubble` are compatible with the matrix `glQ`. -/
instance instFactGlBubble : Fact (IsBubbleCompatible (QuantumGroup.ReductiveDatum.gl m).root
    (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)) :=
  ⟨isBubbleCompatible_of_scalars (a := (QuantumGroup.glCartan m).cartan)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (t := glScalar k m) (fun _ _ hij => coeff_glQ k hij)
    (fun i => by simp [glScalar]) (glBubble_add_root k)⟩

/-- The 2-category of diagrams of `gl_m`, from which `FoamCat.CategorifiedGl` is made: the
2-category `KacMoody.U` of the simple roots and coroots of `gl_m`, the matrix `glQ` and the bubble
parameters `glBubble`, as the type of its objects bundled with its bicategory, its linear
structure and the linearity of horizontal composition. Its objects are the weights
`λ : Fin m → ℤ`, its 1-morphisms the words in `E_i` and `F_i`, composed by concatenation, and its
2-morphisms the combinations of diagrams of dots, crossings, cups and caps of every degree modulo
the relations. It is graded (`FoamCat.CategorifiedGl.grading`). -/
abbrev CategorifiedGl.Diagrams : Bundled.{0} (LinearTwoCategoryStr.{w, w, 0} k) :=
  ⟨KacMoody.U k (QuantumGroup.ReductiveDatum.gl m).root (QuantumGroup.ReductiveDatum.gl m).coroot
      (glQ k m) (glBubble k m),
    inferInstance, inferInstance, inferInstance,
    ⟨LocallyPreadditive.whiskerLeft_add, KacMoody.U.whiskerLeft_smul,
      LocallyPreadditive.add_whiskerRight, KacMoody.U.smul_whiskerRight⟩⟩

variable {m}

/-- The entries of `glQ` are homogeneous of the degrees that the grading asks for. -/
theorem glQ_isWeightedHomogeneous (i j : Fin (m - 1)) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous
      ![(QuantumGroup.glCartan m).pairing i i, (QuantumGroup.glCartan m).pairing j j]
      (glQ k m i j) (-(2 * (QuantumGroup.glCartan m).pairing i j)) := by
  have hd : ∀ a, (QuantumGroup.glCartan m).pairing a a = 2 := fun a => by
    simp [QuantumGroup.CartanDatum.pairing, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A]
  rw [hd, hd, glQ, if_neg hij]
  split_ifs with h
  · have hp : -(2 * (QuantumGroup.glCartan m).pairing i j) = 2 := by
      rcases h with h | h <;>
        simp [QuantumGroup.CartanDatum.pairing, QuantumGroup.glCartan,
          QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, hij, h]
    rw [hp]
    exact (MvPolynomial.isWeightedHomogeneous_X k ![(2 : ℤ), 2] 0).C_mul _ |>.add
      ((MvPolynomial.isWeightedHomogeneous_X k ![(2 : ℤ), 2] 1).C_mul _)
  · have hp : -(2 * (QuantumGroup.glCartan m).pairing i j) = 0 := by
      simp [QuantumGroup.CartanDatum.pairing, QuantumGroup.glCartan,
        QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A,
        Fin.ext_iff]
      omega
    rw [hp]
    exact MvPolynomial.isWeightedHomogeneous_C _ _

/-- The grading of the diagrams of `CategorifiedGl.Diagrams k m` by degree: a dot has degree `2`, a
crossing of `E_i` and `E_j` degree `-a i j`, and the cups and caps the degrees
`1 ± (λ_i - λ_{i+1})` (`FoamCat.CategorifiedGlSanity.dot_cross_mem_deg`,
`FoamCat.CategorifiedGlSanity.unit_counit_mem_deg`). The isomorphism with copies of the diagrams of
Cautis and Lauda preserves it (`FoamCat.CautisLauda.glFunctor_map₂_mem_deg`). No other grading with
scalars in degree zero has these degrees (`FoamCat.CategorifiedGl.eq_grading_iff`).

See more: khovanov-lauda-iii p.21
See more: khovanov-lauda-iii p.26 -/
instance CategorifiedGl.grading : Grading (CategorifiedGl.Diagrams k m) :=
  KacMoody.U.grading k (QuantumGroup.ReductiveDatum.gl m).root
    (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k)

variable (m)

/-- The categorified quantum group of `gl_m` with the signed scalars of Cautis and Lauda, a
graded additive `k`-linear 2-category.  It is isomorphic to the sum over `N` of copies of the
2-category `U_Q(sl_m)` that Cautis and Lauda present by diagrams and relations, with the scalars
`t i (i+1) = -1` and `1` otherwise (`FoamCat.CautisLauda.exists_isIsomorphism_copies`): a tuple `a`
is the weight with the coordinates `a_i - a_{i+1}` in the copy `N = ∑ a_i`, and cups and caps are
rescaled by the signs `glBubble` (`FoamCat.CategorifiedGl.cautisLauda_pieces`,
`FoamCat.CategorifiedGl.cautisLauda_bubbles`, `FoamCat.CategorifiedGl.cautisLauda_cyclic`,
`FoamCat.CategorifiedGl.cautisLauda_mixed`).

The objects are the weights `λ : Fin m → ℤ`, the 1-morphisms the formal finite sums of pairs
`(f, t)` of a word `f` in `E_i` and `F_i` and an integer `t`, the shift, and the 2-morphisms
matrices of combinations of diagrams modulo the relations.  From `(f, t)` to `(g, t')` they have the
degree `t - t'`: the dot goes from `(E_i, 0)` to `(E_i, -2)`, the source's `E_i{2}`.

See more: queffelec-rose-athfraksl-n-foam p.51
See more: queffelec-rose-athfraksl-n-foam p.33
See more: cautis-lauda-implicit-structure p.2
Convention: the shift index is negated, a renaming: `(f, t)` here is the source's `f{-t}`, so its degree (codomain minus domain) is `t - t'`; `η'`, `ε'` scaled by `(-1)^(λ_0+⋯+λ_{i+1})` give its relations; copy `N` of `sl_m`: tuples of sum `N`; nodes from `0`; last letter first; any commutative ring. -/
abbrev CategorifiedGl : Bundled.{0} (LinearTwoCategoryStr k) :=
  ⟨FormalSums (Shifted (CategorifiedGl.Diagrams k m)),
    Shifted.instBicategoryFormalSums (CategorifiedGl.Diagrams k m),
    Shifted.instPreadditiveFormalSumsHom (CategorifiedGl.Diagrams k m),
    Shifted.formalSumsHomLinear k (CategorifiedGl.Diagrams k m)
      fun r _ hx => Submodule.smul_mem _ r hx,
    Shifted.formalSums_bicategoryLinear (fun r _ hx => Submodule.smul_mem _ r hx)
      KacMoody.U.whiskerLeft_smul KacMoody.U.smul_whiskerRight⟩

/-- The bicategory of the categorified quantum group of `gl_m`. -/
instance (priority := high) CategorifiedGl.bicategory : Bicategory (CategorifiedGl k m) :=
  (CategorifiedGl k m).str.bicategory

end FoamCat
