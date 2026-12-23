/-
Tests for the Kac–Moody 2-categories.
-/
import Canon.KacMoody.Grading
import Canon.KacMoody.Half
import Canon.KacMoody.StandardDatum
import Canon.KacMoody.TwoCategory
import Canon.KacMoody.TwoCategory.Sanity.Witnesses.Downward
import Canon.KacMoody.TwoCategory.Sanity.Witnesses.Relations
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.KLR.FlipVertical
import Canon.Lemmas.KacMoody.Brundan.USideInverse
import Canon.Lemmas.KacMoody.BubbleRescale
import Canon.Lemmas.KacMoody.DividedPowerIdempotent
import Canon.Lemmas.KacMoody.FixedPoint.Torsion
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.KacMoody.RankOne
import Canon.Lemmas.KacMoody.SameColour
import Canon.Lemmas.KacMoody.StandardDatum
import Canon.Lemmas.KacMoody.StandardRep
import Canon.Lemmas.KacMoody.StandardRepU
import Canon.Lemmas.KacMoody.TwoColour
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Tests for the Kac–Moody 2-categories

* The defining relations of `KacMoody.A` and `KacMoody.U`, stated in the language of the
  bicategory (whiskering and vertical composition of the generating 2-morphisms): the two
  dualities, the quadratic relation for `Q`, both slides of a dot through a crossing of another
  colour, the nil Hecke relations between dots and crossings, the braid relation on three
  strands with its divided difference of `Q`, the bubbles of degree zero and the cyclicity of
  the dot and of the crossing.
* In `KacMoody.U` the bubbles with dots, which vanish below `⟨h_i, μ⟩ - 1` dots (clockwise) and
  below `-⟨h_i, μ⟩ - 1` dots (counterclockwise) and are the bubble parameter and its inverse at
  these numbers of dots. With the cup `η'` divided and the cap `ε'` multiplied by the bubble
  parameter these two bubbles are identities, as the bubbles of degree zero of Khovanov and
  Lauda are.
* The sideways crossings `σ_ij` from `E_i F_j` to `F_j E_i`, built from a unit, a crossing and a
  counit: in both 2-categories they are invertible for `i ≠ j`, and for `i = j` at the weights
  `μ` with `⟨h_i, μ⟩ = 0`; at the weights with `⟨h_i, μ⟩ = 1` the 1-morphism `E_i F_i 1_μ` is the
  sum of `F_i E_i 1_μ` and `1_μ`.
* The extended `sl₂` relations of `KacMoody.U` at every weight `μ`: there are `ψ` and `φ_n`
  (`n < ⟨h_i, μ⟩`) with `σ_ii ; ψ + ∑_n x^n ; ε ; φ_n = 1` on `E_i F_i 1_μ` and
  `φ_n ; x^m ; ε = δ_mn`, and with `ψ ; σ_ii = 1` when `⟨h_i, μ⟩ ≥ 0`; and there are `ψ` and `χ_n`
  (`n < -⟨h_i, μ⟩`) with `ψ ; σ_ii + ∑_n χ_n ; η ; x^n = 1` on `F_i E_i 1_μ` and
  `η ; x^m ; χ_n = δ_mn`, and with `σ_ii ; ψ = 1` when `⟨h_i, μ⟩ ≤ 0`. So `E_i F_i 1_μ` is the sum
  of `F_i E_i 1_μ` and `⟨h_i, μ⟩` copies of `1_μ`, or `F_i E_i 1_μ` the sum of `E_i F_i 1_μ` and
  `-⟨h_i, μ⟩` copies of `1_μ`, as in `KacMoody.A`.
* The fake bubbles of `KacMoody.U`: in the regions with `⟨h_i, μ⟩ = d ≥ 0` the series of the
  counterclockwise bubbles times that of the clockwise ones, and for `⟨h_i, μ⟩ = -d ≤ 0` the
  product in the other order, has vanishing coefficients in the degrees `1, …, d`.
* The mixed relations of `KacMoody.U` with coefficient exactly one: for `i ≠ j` the composites
  `σ_ij ; σ'_ij` and `σ'_ij ; σ_ij` are identities, with no scalar.
* In `KacMoody.A`, where the maps `ρ_{i,λ}` are inverted, the counit at a weight `μ` with
  `⟨h_i, μ⟩ > 0` has a right inverse and the unit at a weight `λ` with `⟨h_i, λ⟩ < 0` has a left
  inverse.  At every weight the entries `φ_n` and `χ_n` of the inverse of `ρ` are dual to the
  counit preceded by `m` dots and to the unit followed by `m` dots: the composite is the
  identity for `m = n` and zero for `m ≠ n`; and `σ_ii ; ψ + ∑_n x^n ; ε ; φ_n` is the identity
  of `E_i F_i 1_μ`, whatever the number of terms.  On the other side
  `ψ ; σ_ii + ∑_n χ_n ; η ; x^n` is the identity of `F_i E_i 1_μ`, with `σ_ii ; χ_n = 0` and
  `η ; x^n ; ψ = 0`, and `σ_ii ; ψ = 1` when `⟨h_i, μ⟩ ≤ 0`; at the weights with
  `⟨h_i, μ⟩ = -1` the 1-morphism `F_i E_i 1_μ` is the sum of `E_i F_i 1_μ` and `1_μ`.
* The setting of the sources, a Cartan datum with `⟨h_i, α_j⟩ = a_ij` and the matrix `Q` of
  Khovanov and Lauda: the double crossings of two different colours take the form of the
  sources (the identity for orthogonal colours, `-a_ij` dots on one strand plus `-a_ji` dots on
  the other otherwise), and the conditions on `⟨h_i, μ⟩` become conditions on `⟨h_i, λ⟩ + 2`;
  with bubble parameters `1` the bubbles with `⟨h_i, μ⟩ - 1` and with `-⟨h_i, μ⟩ - 1` dots are
  identities.
* The compatibility of bubble parameters with `Q` that `KacMoody.U` assumes: the parameters `1`
  are compatible with the matrix of Khovanov and Lauda; for `sl₂` the compatible parameters are
  those with `c (μ + 2) = c μ`, for `sl₂ × sl₂` with the scalar `t` off the diagonal of `Q` those
  with `c (μ + α_j) i = t * c μ i` for `i ≠ j`, and for `sl₃` with the entries `a u + b v`,
  `b u + a v` of `Q` those with the factors `a`, `b`; for each of these data there are compatible
  parameters and there are parameters that are not.
* In `KacMoody.A` the 1-morphisms are generated by the `E_i` and the `F_i`, which for linearly
  independent simple roots are the only 1-morphisms with at most one letter between their weights.
* The two-dimensional representation of `sl₂` as a model of both 2-categories: linear forms on
  the 2-morphisms that are multiplicative and take prescribed values on the generators. They
  show that the generators are not zero, that the dot is not a scalar and that the clockwise
  bubbles with dots in the region `1` are not zero.
* The tensor product of the two-dimensional representations of the factors of `sl₂ × sl₂` as a
  model of both 2-categories, for an off-diagonal scalar `t` in `Q` and bubble parameters
  compatible with it: it shows that the crossings of two strands of different colours are not
  zero, and it tests their cyclicity and the mixed relations.
* The standard representation of `sl₃` as a model of `KacMoody.A`, for a matrix `Q` whose
  entries `Q_{false,true}(u, v) = a u + b v` and `Q_{true,false}(u, v) = b u + a v` are not
  constant and differ from each other: linear forms on the 2-morphisms that take prescribed
  values on the diagrams between supported words, are multiplicative and send the two dots of
  `E_false E_true 1_{(0, -1)}` to scalars `ξ true`, `ξ false` with
  `Q_{true,false}(ξ true, ξ false) = 0`. It tests which entry of `Q` and which order of the
  variables the quadratic relation takes.
* The left curl on `E_i 1_λ` in `KacMoody.U` at the weights with `⟨h_i, λ⟩ = 0`, which is
  `-c λ i`; and for `sl₂` over the integers with `Q = 0` and bubble parameters `1`: no non-zero
  integer multiple of the identity 2-morphism of a 1-morphism vanishes, and the crossing of
  `E E 1_λ` is not zero at any weight. This tests the signs of the two curl relations and of the
  relations on `E_i F_i 1_λ` and `F_i E_i 1_λ`: with one of them changed, twice the identity of
  `E 1_{-2}` or of `E 1_0` would vanish.
* For `sl₂` over an integral domain with `Q = 0`, no 1-morphism of `KacMoody.A` is zero, at any
  weight. This tests the numbers of dots in the relations for the inverses of the maps `ρ`: with one
  dot too many in `ψ ; x^n ; ε = 0`, the 1-morphism `E E 1_{-3}` would be zero.
* The standard representation of `sl₃` and the law of the bubble parameters in `KacMoody.U`: for
  the matrix `Q` above, whose leading coefficients are `t_{false,true} = a` and
  `t_{true,false} = b`, and bubble parameters with `c (λ + α_j) i = t_ij c λ i`, the 1-morphisms
  `E_false 1_{(-1, 1)}` and `E_true 1_{(0, -1)}` are not zero. This tests which coefficient of
  which entry of `Q` the law takes.
* The common relations on three strands `E_i E_j E_l` against Rouquier's category `B` of quiver
  Hecke algebras (`KacMoody.B`): rewritten in the dots and crossings of `B`, each of them lies in
  the ideal of the relations of `B`, when `Q_ss = 0`.
* The degrees of the generators for the gradings `KacMoody.A.grading` and `KacMoody.U.grading`
  of a Cartan datum: `2 d_i` for a dot, `-d_i a_ij` for a crossing, `d_i (1 + ⟨h_i, λ⟩)` and
  `d_i (1 - ⟨h_i, λ⟩)` for the unit and the counit of `KacMoody.A`, and for the units and counits
  of the two dualities in `KacMoody.U` the four degrees `d_i (1 ± ⟨h_i, μ⟩)`.
* The strands `F_i` of `KacMoody.A`: the conjugates of the dots and of the crossing under the
  duality satisfy on `F_i F_i` the nil Hecke relations with the order of composition reversed.
* The infinite Grassmannian relation of `KacMoody.U` in the degrees of the fake bubbles: they
  invert the series of the bubbles of the other orientation. And the exact scalars of the mixed
  relations in the normalisation with bubbles of degree zero equal to `1`: with the cups and
  caps so rescaled and compatible parameters, the sideways crossings of different colours compose
  to `t_ji`.
* The strands `F_i` of `KacMoody.U`: the mates of the dots and of the crossings, rescaled by units
  `t_ij`, satisfy the quiver Hecke relations for the matrix `Q_ij / (t_ij t_ji)`, with the opposite
  sign in the nil Hecke relations.
* The powers of `E_i` and of `F_i` in `KacMoody.A` and in `KacMoody.U`, composed of the generating
  1-morphisms: their dots and crossings satisfy the relations of the nil Hecke ring, on `F_i ^ n`
  with the crossings negated.
* The powers of `E_i` and `F_i` in `KacMoody.A` are dual, and this duality turns the dots and
  crossings on `E_i ^ n` into those on `F_i ^ n`, in the reversed order of the strands.
* The bubble parameters are harmless: two compatible choices for the same `Q` give 2-categories
  that differ by a rescaling of `η'` and `ε'`, bijective on 2-morphisms.
* The setting of the sources, a Cartan datum with `⟨h_i, α_j⟩ = a_ij`, `Q i i = 0` and a
  homogeneous `Q`: when the simple roots are linearly independent every choice of units `t_ij`
  as leading coefficients has compatible bubble parameters, and then the objects of
  `KacMoody.U` are the weights, the dot has degree `i · i` and the crossing of two strands of
  one colour squares to zero.
-/

namespace KacMoody.Sanity

universe u v w w'

open CategoryTheory PresentedBicategory Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Specific

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

/-- Every object of `A` is a weight, exactly once. -/
theorem A_obj_bijective : Function.Bijective (A.obj k α h Q) :=
  ⟨fun _ _ e => congrArg PresentedBicategory.as e, fun a => ⟨a.as, rfl⟩⟩

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Every object of `U` is a weight, exactly once. -/
theorem U_obj_bijective : Function.Bijective (U.obj k α h Q c) :=
  ⟨fun _ _ e => congrArg PresentedBicategory.as e, fun a => ⟨a.as, rfl⟩⟩

/-- A word carries a weight `λ` to `λ` plus the weight of the word: the sum of the simple roots
`α_i` over its letters `E_i = (1, i)` minus the sum of the `α_i` over its letters
`F_i = (-1, i)`. -/
theorem wordAct_act_eq_add_sum (w : List (Letter I)) (lam : X) :
    wordAct (act α) w lam = lam + (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
  induction w with
  | nil => simp [wordAct]
  | cons l w ih =>
    have hl : wordAct (act α) (l :: w) lam = act α l (wordAct (act α) w lam) := rfl
    rw [hl, ih, act, List.map_cons, List.sum_cons]
    abel

/-- The 1-morphisms of `A` from the weight `λ` to the weight `μ` are the words in the letters
`E_i = (1, i)` and `F_i = (-1, i)` of weight `μ - λ`, the weight of a word being the sum of the
`α_i` over its letters `E_i` minus the sum of the `α_i` over its letters `F_i`. -/
theorem A_exists_hom_val_eq_iff (lam mu : X) (w : List (Letter I)) :
    (∃ f : A.obj k α h Q lam ⟶ A.obj k α h Q mu, f.1 = w) ↔
      mu - lam = (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
  have key : wordAct (act α) w lam = mu ↔
      mu - lam = (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
    rw [wordAct_act_eq_add_sum, sub_eq_iff_eq_add', eq_comm]
  exact ⟨fun ⟨f, hf⟩ => key.1 (hf ▸ f.2), fun hw => ⟨homMk w (key.2 hw), rfl⟩⟩

/-- The 1-morphisms of `U` from the weight `λ` to the weight `μ` are the words in the letters
`E_i = (1, i)` and `F_i = (-1, i)` of weight `μ - λ`, the weight of a word being the sum of the
`α_i` over its letters `E_i` minus the sum of the `α_i` over its letters `F_i`. -/
theorem U_exists_hom_val_eq_iff (lam mu : X) (w : List (Letter I)) :
    (∃ f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu, f.1 = w) ↔
      mu - lam = (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
  have key : wordAct (act α) w lam = mu ↔
      mu - lam = (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
    rw [wordAct_act_eq_add_sum, sub_eq_iff_eq_add', eq_comm]
  exact ⟨fun ⟨f, hf⟩ => key.1 (hf ▸ f.2), fun hw => ⟨homMk w (key.2 hw), rfl⟩⟩

/-- The word of `E_i 1_λ` in `A` has the single letter `(1, i)`, whatever name its target has. -/
theorem A_E_val (i : I) (lam mu : X) (hw : lam + α i = mu) :
    (A.E k α h Q i lam mu hw).1 = [(1, i)] := rfl

/-- The word of `F_i 1_λ` in `A` has the single letter `(-1, i)`, whatever name its target
has. -/
theorem A_F_val (i : I) (lam mu : X) (hw : lam - α i = mu) :
    (A.F k α h Q i lam mu hw).1 = [(-1, i)] := rfl

/-- The word of `E_i 1_λ` in `U` has the single letter `(1, i)`, whatever name its target has. -/
theorem U_E_val (i : I) (lam mu : X) (hw : lam + α i = mu) :
    (U.E k α h Q c i lam mu hw).1 = [(1, i)] := rfl

/-- The word of `F_i 1_λ` in `U` has the single letter `(-1, i)`, whatever name its target
has. -/
theorem U_F_val (i : I) (lam mu : X) (hw : lam - α i = mu) :
    (U.F k α h Q c i lam mu hw).1 = [(-1, i)] := rfl

/-- For `sl₂` the word of `E 1_λ` in `A` is the one letter `E`: it is not a longer word of the
same weight, such as `E F E`. -/
theorem A_E_val_sl2 : ∀ (i : Unit) (lam mu : ℤ) (hw : lam + 2 = mu),
    (A.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      i lam mu hw).1 = [(1, i)] :=
  fun _ _ _ _ => rfl

/-- For `sl₂` the word of `F 1_λ` in `A` is the one letter `F`: it is not a longer word of the
same weight, such as `F E F`. -/
theorem A_F_val_sl2 : ∀ (i : Unit) (lam mu : ℤ) (hw : lam - 2 = mu),
    (A.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      i lam mu hw).1 = [(-1, i)] :=
  fun _ _ _ _ => rfl

/-- For `sl₂` the word of `E 1_λ` in `U` is the one letter `E`: it is not a longer word of the
same weight, such as `E F E`. -/
theorem U_E_val_sl2 : ∀ (i : Unit) (lam mu : ℤ) (hw : lam + 2 = mu),
    (U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1)
      i lam mu hw).1 = [(1, i)] :=
  fun _ _ _ _ => rfl

/-- For `sl₂` the word of `F 1_λ` in `U` is the one letter `F`: it is not a longer word of the
same weight, such as `F E F`. -/
theorem U_F_val_sl2 : ∀ (i : Unit) (lam mu : ℤ) (hw : lam - 2 = mu),
    (U.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1)
      i lam mu hw).1 = [(-1, i)] :=
  fun _ _ _ _ => rfl

/-- In `A`, the composite `F_i E_i 1_λ` of `E_i 1_λ` followed by `F_i 1_{λ + α_i}` is the word
`F_i E_i`, and `E_i F_i 1_λ` is the word `E_i F_i`: the letter that acts first stands last. -/
theorem A_E_comp_F_val (i : I) (lam : X) :
    (A.E k α h Q i lam (lam + α i) rfl ≫
        A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i))).1 = [(-1, i), (1, i)] ∧
      (A.F k α h Q i lam (lam - α i) rfl ≫
        A.E k α h Q i (lam - α i) lam (sub_add_cancel lam (α i))).1 = [(1, i), (-1, i)] :=
  ⟨rfl, rfl⟩

/-- In `U`, the composite `F_i E_i 1_λ` of `E_i 1_λ` followed by `F_i 1_{λ + α_i}` is the word
`F_i E_i`, and `E_i F_i 1_λ` is the word `E_i F_i`: the letter that acts first stands last. -/
theorem U_E_comp_F_val (i : I) (lam : X) :
    (U.E k α h Q c i lam (lam + α i) rfl ≫
        U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))).1 =
        [(-1, i), (1, i)] ∧
      (U.F k α h Q c i lam (lam - α i) rfl ≫
        U.E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i))).1 = [(1, i), (-1, i)] :=
  ⟨rfl, rfl⟩

/-- In `A`, the unit and the counit satisfy the first triangle identity. -/
theorem A_left_triangle (i : I) (lam : X) :
    leftZigzag (A.unit k α h Q i lam) (A.counit k α h Q i (lam + α i)) =
      (λ_ (A.E k α h Q i lam (lam + α i) rfl)).hom ≫ (ρ_ _).inv :=
  left_triangle (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `A`, the unit and the counit satisfy the second triangle identity. -/
theorem A_right_triangle (i : I) (lam : X) :
    rightZigzag (A.unit k α h Q i lam) (A.counit k α h Q i (lam + α i)) =
      (ρ_ (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))).hom ≫ (λ_ _).inv :=
  right_triangle (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `A`, `F_i 1_{λ + α_i}` is right adjoint to `E_i 1_λ`, with unit `η` and counit `ε`. -/
noncomputable def A_adjunction (i : I) (lam : X) :
    Bicategory.Adjunction (A.E k α h Q i lam (lam + α i) rfl) (A.F k α h Q i (lam + α i) lam
        (add_sub_cancel_right lam (α i))) where
  unit := A.unit k α h Q i lam
  counit := A.counit k α h Q i (lam + α i)
  left_triangle := A_left_triangle k α h Q i lam
  right_triangle := A_right_triangle k α h Q i lam

/-- In `A`, the counit `ε_{i,μ}` has a right inverse when `⟨h_i, μ⟩ > 0`: the identity `1_μ` is
a retract of `E_i F_i 1_μ`, as the invertibility of `ρ_{i,μ}` demands. -/
theorem A_exists_comp_counit_eq_id (i : I) (lam : X) (hd : 0 < h i (lam + α i)) :
    ∃ φ : 𝟙 (A.obj k α h Q (lam + α i)) ⟶ A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α
        i)) ≫ A.E k α h Q i lam (lam + α i) rfl,
      φ ≫ A.counit k α h Q i (lam + α i) = 𝟙 _ :=
  exists_comp_counit_eq_id (fun _ _ _ => Set.subset_union_right) i lam hd

/-- In `A`, the unit `η_{i,λ}` has a left inverse when `⟨h_i, λ⟩ < 0`: the identity `1_λ` is a
retract of `F_i E_i 1_λ`, as the invertibility of `ρ_{i,λ}` demands. -/
theorem A_exists_unit_comp_eq_id (i : I) (lam : X) (hd : h i lam < 0) :
    ∃ χ : A.E k α h Q i lam (lam + α i) rfl ≫ A.F k α h Q i (lam + α i) lam (add_sub_cancel_right
        lam (α i)) ⟶ 𝟙 (A.obj k α h Q lam),
      A.unit k α h Q i lam ≫ χ = 𝟙 _ :=
  exists_unit_comp_eq_id (fun _ _ _ => Set.subset_union_right) i lam hd

/-- In `U`, the unit and the counit satisfy the first triangle identity. -/
theorem U_left_triangle (i : I) (lam : X) :
    leftZigzag (U.unit k α h Q c i lam) (U.counit k α h Q c i (lam + α i)) =
      (λ_ (U.E k α h Q c i lam (lam + α i) rfl)).hom ≫ (ρ_ _).inv :=
  left_triangle (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `U`, the unit and the counit satisfy the second triangle identity. -/
theorem U_right_triangle (i : I) (lam : X) :
    rightZigzag (U.unit k α h Q c i lam) (U.counit k α h Q c i (lam + α i)) =
      (ρ_ (U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)))).hom ≫ (λ_ _).inv :=
  right_triangle (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `U`, `F_i 1_{λ + α_i}` is right adjoint to `E_i 1_λ`, with unit `η` and counit `ε`. -/
noncomputable def U_adjunction (i : I) (lam : X) :
    Bicategory.Adjunction (U.E k α h Q c i lam (lam + α i) rfl) (U.F k α h Q c i (lam + α i) lam
        (add_sub_cancel_right lam (α i))) where
  unit := U.unit k α h Q c i lam
  counit := U.counit k α h Q c i (lam + α i)
  left_triangle := U_left_triangle k α h Q c i lam
  right_triangle := U_right_triangle k α h Q c i lam

/-- In `A`, a dot on the strand `E_i` slides through a crossing with a strand `E_j` of another
colour. -/
theorem A_dot_comp_cross (i j : I) (hij : i ≠ j) (lam : X) :
    (A.E k α h Q j lam (lam + α j) rfl ◁ A.dot k α h Q i (lam + α j)) ≫ A.cross k α h Q i j lam =
      A.cross k α h Q i j lam ≫
        ((A.dot k α h Q i lam ▷ A.E k α h Q j (lam + α i) (lam + α i + α j) rfl) ▷ eqToHom _) :=
  dot_comp_cross (Q := Q) (fun _ _ _ => Set.subset_union_left) i j hij lam

/-- In `A`, a dot on the strand `E_j` slides through a crossing with a strand `E_i` of another
colour: the second slide, for the strand on the right of the source of the crossing. -/
theorem A_dot_comp_cross' (i j : I) (hij : i ≠ j) (lam : X) :
    (A.dot k α h Q j lam ▷ A.E k α h Q i (lam + α j) (lam + α j + α i) rfl) ≫
        A.cross k α h Q i j lam =
      A.cross k α h Q i j lam ≫
        ((A.E k α h Q i lam (lam + α i) rfl ◁ A.dot k α h Q j (lam + α i)) ▷ eqToHom _) :=
  dot_comp_cross' (Q := Q) (fun _ _ _ => Set.subset_union_left) i j hij lam

/-- In `A`, the nil Hecke relation between the dots and the crossing of two strands of the same
colour: a dot on the left strand before the crossing minus a dot on the right strand after the
crossing is the identity. -/
theorem A_dot_comp_cross_self (i : I) (lam : X) :
    ((A.E k α h Q i lam (lam + α i) rfl ◁ A.dot k α h Q i (lam + α i)) ≫ A.cross k α h Q i i lam -
      A.cross k α h Q i i lam ≫
        ((A.dot k α h Q i lam ▷ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl) ▷ eqToHom _)) ≫ (ρ_
            _).hom = 𝟙 _ :=
  dot_comp_cross_self (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `A`, the second nil Hecke relation: a dot on the right strand before the crossing minus
a dot on the left strand after the crossing is minus the identity. -/
theorem A_dot_comp_cross_self' (i : I) (lam : X) :
    ((A.dot k α h Q i lam ▷ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl) ≫ A.cross k α h Q i i
        lam -
      A.cross k α h Q i i lam ≫
        ((A.E k α h Q i lam (lam + α i) rfl ◁ A.dot k α h Q i (lam + α i)) ▷ eqToHom _)) ≫ (ρ_
            _).hom = -𝟙 _ :=
  dot_comp_cross_self' (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `A`, the square of the crossing of two strands of the same colour `i` is zero when
`Q i i = 0`. -/
theorem A_cross_comp_cross_self (i : I) (hQ : Q i i = 0) (lam : X) :
    A.cross k α h Q i i lam ≫ (ρ_ _).hom ≫ A.cross k α h Q i i lam = 0 :=
  cross_comp_cross_self (fun _ _ _ => Set.subset_union_left) i hQ lam

/-- In `U`, a dot on the strand `E_i` slides through a crossing with a strand `E_j` of another
colour. -/
theorem U_dot_comp_cross (i j : I) (hij : i ≠ j) (lam : X) :
    (U.E k α h Q c j lam (lam + α j) rfl ◁ U.dot k α h Q c i (lam + α j)) ≫ U.cross k α h Q c i j
        lam =
      U.cross k α h Q c i j lam ≫
        ((U.dot k α h Q c i lam ▷ U.E k α h Q c j (lam + α i) (lam + α i + α j) rfl) ▷ eqToHom _) :=
  dot_comp_cross (Q := Q) (fun _ _ _ => Set.subset_union_left) i j hij lam

/-- In `U`, a dot on the strand `E_j` slides through a crossing with a strand `E_i` of another
colour: the second slide, for the strand on the right of the source of the crossing. -/
theorem U_dot_comp_cross' (i j : I) (hij : i ≠ j) (lam : X) :
    (U.dot k α h Q c j lam ▷ U.E k α h Q c i (lam + α j) (lam + α j + α i) rfl) ≫
        U.cross k α h Q c i j lam =
      U.cross k α h Q c i j lam ≫
        ((U.E k α h Q c i lam (lam + α i) rfl ◁ U.dot k α h Q c j (lam + α i)) ▷ eqToHom _) :=
  dot_comp_cross' (Q := Q) (fun _ _ _ => Set.subset_union_left) i j hij lam

/-- In `U`, the nil Hecke relation between the dots and the crossing of two strands of the same
colour: a dot on the left strand before the crossing minus a dot on the right strand after the
crossing is the identity. -/
theorem U_dot_comp_cross_self (i : I) (lam : X) :
    ((U.E k α h Q c i lam (lam + α i) rfl ◁ U.dot k α h Q c i (lam + α i)) ≫ U.cross k α h Q c i i
        lam -
      U.cross k α h Q c i i lam ≫
        ((U.dot k α h Q c i lam ▷ U.E k α h Q c i (lam + α i) (lam + α i + α i) rfl) ▷ eqToHom _)) ≫
            (ρ_ _).hom =
      𝟙 _ :=
  dot_comp_cross_self (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `U`, the second nil Hecke relation: a dot on the right strand before the crossing minus
a dot on the left strand after the crossing is minus the identity. -/
theorem U_dot_comp_cross_self' (i : I) (lam : X) :
    ((U.dot k α h Q c i lam ▷ U.E k α h Q c i (lam + α i) (lam + α i + α i) rfl) ≫ U.cross k α h Q c
        i i lam -
      U.cross k α h Q c i i lam ≫
        ((U.E k α h Q c i lam (lam + α i) rfl ◁ U.dot k α h Q c i (lam + α i)) ▷ eqToHom _)) ≫ (ρ_
            _).hom =
      -𝟙 _ :=
  dot_comp_cross_self' (Q := Q) (fun _ _ _ => Set.subset_union_left) i lam

/-- In `U`, the square of the crossing of two strands of the same colour `i` is zero when
`Q i i = 0`. -/
theorem U_cross_comp_cross_self (i : I) (hQ : Q i i = 0) (lam : X) :
    U.cross k α h Q c i i lam ≫ (ρ_ _).hom ≫ U.cross k α h Q c i i lam = 0 :=
  cross_comp_cross_self (fun _ _ _ => Set.subset_union_left) i hQ lam

/-- In `U`, the clockwise bubble of colour `i` without dots in a region `μ = λ + α_i` with
`⟨h_i, μ⟩ = 1` is the scalar `c μ i`. -/
theorem U_lunit_comp_counit (i : I) (lam : X) (hd : h i (lam + α i) = 1) :
    U.lunit k α h Q c i (lam + α i) ≫ U.counit k α h Q c i (lam + α i) = (c (lam + α i) i : k) • 𝟙 _
        :=
  lunit_comp_counit (fun _ _ _ => Set.subset_union_right) i lam hd

/-- In `U`, the counterclockwise bubble of colour `i` without dots in a region `λ` with
`⟨h_i, λ⟩ = -1` is the inverse of the scalar `c λ i`. -/
theorem U_unit_comp_lcounit (i : I) (lam : X) (hd : h i lam = -1) :
    U.unit k α h Q c i lam ≫ U.lcounit k α h Q c i lam = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 _ :=
  unit_comp_lcounit (fun _ _ _ => Set.subset_union_right) i lam hd

/-- In `U`, the left curl on `E_i 1_λ` in a region `λ` with `⟨h_i, λ⟩ = 0`: the class of the
diagram `(E_i η') ; (τ_ii F_i) ; (E_i ε)` is minus the bubble parameter `c λ i` times the
identity. -/
theorem U_lunit_comp_cross_comp_counit (i : I) (lam : X) (hd : h i lam = 0) :
    ∃ hm, cell (U.E k α h Q c i lam (lam + α i) rfl) (U.E k α h Q c i lam (lam + α i) rfl)
        (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) []) hm = (-(c lam i : k)) • 𝟙 _ := by
  have hmem := extendedRel_mem_ideal (h := h) (c := c)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (fun _ _ _ => Set.subset_union_right) (lam := lam) (x := [(1, i)]) (y := [(1, i)])
    (ρ := gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.counit i) [] +
      ∑ f ∈ Finset.range (1 - h i lam).toNat,
        gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
          whisk k [(1, i)] [] (cwBubble k α h c lam i f))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))
  have key : ∃ hm, cell (Presented.E i lam : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)) ⟶ _)
      (Presented.E i lam)
      (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.counit i) []) hm = (-(c lam i : k)) • 𝟙 _ := by
    refine ⟨mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [(1, i)] i [])
      (gen_cross_mem_cells lam [] i i [(-1, i)])) (gen_counit_mem_cells lam [(1, i)] i []), ?_⟩
    rw [id_eq_cell, ← cell_smul, cell_eq_cell_iff]
    simpa [hd, cwBubble, invSeries, Algebra.algebraMap_eq_smul_one, Presented.E] using hmem
  exact key

/-- In `U`, the unit `η'` and the counit `ε'` satisfy the first triangle identity. -/
theorem U_left_triangle' (i : I) (lam : X) :
    leftZigzag (f := U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))) (g := U.E k α
        h Q c i lam (lam + α i) rfl)
        (U.lunit k α h Q c i (lam + α i)) (U.lcounit k α h Q c i lam) =
      (λ_ (U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)))).hom ≫ (ρ_ _).inv :=
  left_triangle' (fun _ _ _ => Set.subset_union_right) i lam

/-- In `U`, the unit `η'` and the counit `ε'` satisfy the second triangle identity. -/
theorem U_right_triangle' (i : I) (lam : X) :
    rightZigzag (f := U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))) (g := U.E k
        α h Q c i lam (lam + α i) rfl)
        (U.lunit k α h Q c i (lam + α i)) (U.lcounit k α h Q c i lam) =
      (ρ_ (U.E k α h Q c i lam (lam + α i) rfl)).hom ≫ (λ_ _).inv :=
  right_triangle' (fun _ _ _ => Set.subset_union_right) i lam

/-- In `U`, `F_i 1_{λ + α_i}` is also left adjoint to `E_i 1_λ`, with unit `η'` and counit
`ε'`. -/
noncomputable def U_adjunction' (i : I) (lam : X) :
    Bicategory.Adjunction (U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))) (U.E k
        α h Q c i lam (lam + α i) rfl) where
  unit := U.lunit k α h Q c i (lam + α i)
  counit := U.lcounit k α h Q c i lam
  left_triangle := U_left_triangle' k α h Q c i lam
  right_triangle := U_right_triangle' k α h Q c i lam

/-- In `A`, the quadratic relation (1) of Rouquier, `τ_st ∘ τ_ts = Q_st(E_t x_s, x_t E_s)` with
`s = j` and `t = i`: the crossing `τ_ij` followed by the crossing `τ_ji` is the polynomial
`Q j i` in the dot on the strand `E_j` (first variable) and the dot on the strand `E_i` (second
variable), as an endomorphism of `E_i E_j 1_λ`. -/
theorem A_cross_comp_cross (i j : I) (lam : X) :
    A.cross k α h Q i j lam ≫ (A.cross k α h Q j i lam ▷ eqToHom _) ≫
        eqToHom (show ((A.E k α h Q j lam (lam + α j) rfl ≫ A.E k α h Q i (lam + α j) (lam + α j + α
            i) rfl) ≫ eqToHom _) ≫ eqToHom _ =
          A.E k α h Q j lam (lam + α j) rfl ≫ A.E k α h Q i (lam + α j) (lam + α j + α i) rfl from
              Subtype.ext (by simp)) =
      ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        (End.of (A.dot k α h Q j lam ▷ A.E k α h Q i (lam + α j) (lam + α j + α i) rfl) ^ m 0 *
          End.of (A.E k α h Q j lam (lam + α j) rfl ◁ A.dot k α h Q i (lam + α j)) ^ m 1) :=
  cross_comp_cross (fun _ _ _ => Set.subset_union_left) i j lam

/-- In `A` for a matrix with `Q_ij(u, v) = Q_ji(v, u)`, as in §3.2.3 of Rouquier, the quadratic
relation reads the same from either strand: `τ_ij` followed by `τ_ji` is also the polynomial
`Q i j` in the dot on the strand `E_i` (first variable) and the dot on the strand `E_j` (second
variable). -/
theorem A_cross_comp_cross_of_symm
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (i j : I)
    (lam : X) :
    A.cross k α h Q i j lam ≫ (A.cross k α h Q j i lam ▷ eqToHom _) ≫
        eqToHom (show ((A.E k α h Q j lam (lam + α j) rfl ≫ A.E k α h Q i (lam + α j) (lam + α j + α
            i) rfl) ≫ eqToHom _) ≫ eqToHom _ =
          A.E k α h Q j lam (lam + α j) rfl ≫ A.E k α h Q i (lam + α j) (lam + α j + α i) rfl from
              Subtype.ext (by simp)) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        (End.of (A.E k α h Q j lam (lam + α j) rfl ◁ A.dot k α h Q i (lam + α j)) ^ m 0 *
          End.of (A.dot k α h Q j lam ▷ A.E k α h Q i (lam + α j) (lam + α j + α i) rfl) ^ m 1) :=
  cross_comp_cross_of_symm (fun _ _ _ => Set.subset_union_left) hQ i j lam

/-- In `U`, the quadratic relation: the crossing `τ_ij` followed by the crossing `τ_ji` is the
polynomial `Q j i` in the dot on the strand `E_j` (first variable) and the dot on the strand
`E_i` (second variable), as an endomorphism of `E_i E_j 1_λ`. -/
theorem U_cross_comp_cross (i j : I) (lam : X) :
    U.cross k α h Q c i j lam ≫ (U.cross k α h Q c j i lam ▷ eqToHom _) ≫
        eqToHom (show ((U.E k α h Q c j lam (lam + α j) rfl ≫ U.E k α h Q c i (lam + α j) (lam + α j
            + α i) rfl) ≫ eqToHom _) ≫
          eqToHom _ = U.E k α h Q c j lam (lam + α j) rfl ≫ U.E k α h Q c i (lam + α j) (lam + α j +
              α i) rfl from
            Subtype.ext (by simp)) =
      ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        (End.of (U.dot k α h Q c j lam ▷ U.E k α h Q c i (lam + α j) (lam + α j + α i) rfl) ^ m 0 *
          End.of (U.E k α h Q c j lam (lam + α j) rfl ◁ U.dot k α h Q c i (lam + α j)) ^ m 1) :=
  cross_comp_cross (fun _ _ _ => Set.subset_union_left) i j lam

/-- In `U` for a matrix with `Q_ij(u, v) = Q_ji(v, u)`, as the sources take it, the quadratic
relation has the form of Khovanov, Lauda and Webster: `τ_ij` followed by `τ_ji` is the
polynomial `Q i j` in the dot on the strand `E_i` (first variable) and the dot on the strand
`E_j` (second variable), as an endomorphism of `E_i E_j 1_λ`. -/
theorem U_cross_comp_cross_of_symm
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (i j : I)
    (lam : X) :
    U.cross k α h Q c i j lam ≫ (U.cross k α h Q c j i lam ▷ eqToHom _) ≫
        eqToHom (show ((U.E k α h Q c j lam (lam + α j) rfl ≫ U.E k α h Q c i (lam + α j) (lam + α j
            + α i) rfl) ≫ eqToHom _) ≫
          eqToHom _ = U.E k α h Q c j lam (lam + α j) rfl ≫ U.E k α h Q c i (lam + α j) (lam + α j +
              α i) rfl from
            Subtype.ext (by simp)) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        (End.of (U.E k α h Q c j lam (lam + α j) rfl ◁ U.dot k α h Q c i (lam + α j)) ^ m 0 *
          End.of (U.dot k α h Q c j lam ▷ U.E k α h Q c i (lam + α j) (lam + α j + α i) rfl) ^ m 1)
              :=
  cross_comp_cross_of_symm (fun _ _ _ => Set.subset_union_left) hQ i j lam

/-- In `A`, the braid relation (2) of Rouquier when `i ≠ l`: the two ways of crossing the three
strands of `E_i E_j E_l 1_λ` agree, `τ_ij E_l ; E_j τ_il ; τ_jl E_i = E_i τ_jl ; τ_il E_j ;
E_l τ_ij` as 2-morphisms to `E_l E_j E_i 1_λ`. -/
theorem A_cross_braid (i j l : I) (hil : i ≠ l) (lam mu : X)
    (hw : lam + α l + α j + α i = mu) :
    onFstSnd (A.cross k α h Q i j (lam + α l)) hw ≫ onSndThd (A.cross k α h Q i l lam) _ ≫
        onFstSnd (A.cross k α h Q j l (lam + α i)) _ =
      onSndThd (A.cross k α h Q j l lam) hw ≫ onFstSnd (A.cross k α h Q i l (lam + α j)) _ ≫
        onSndThd (A.cross k α h Q i j lam) _ :=
  cross_braid (fun _ _ _ => Set.subset_union_left) i j l hil lam mu hw

/-- In `U`, the braid relation when `i ≠ l`: the two ways of crossing the three strands of
`E_i E_j E_l 1_λ` agree, `τ_ij E_l ; E_j τ_il ; τ_jl E_i = E_i τ_jl ; τ_il E_j ; E_l τ_ij` as
2-morphisms to `E_l E_j E_i 1_λ`. -/
theorem U_cross_braid (i j l : I) (hil : i ≠ l) (lam mu : X)
    (hw : lam + α l + α j + α i = mu) :
    onFstSnd (U.cross k α h Q c i j (lam + α l)) hw ≫ onSndThd (U.cross k α h Q c i l lam) _ ≫
        onFstSnd (U.cross k α h Q c j l (lam + α i)) _ =
      onSndThd (U.cross k α h Q c j l lam) hw ≫
        onFstSnd (U.cross k α h Q c i l (lam + α j)) _ ≫
          onSndThd (U.cross k α h Q c i j lam) _ :=
  cross_braid (fun _ _ _ => Set.subset_union_left) i j l hil lam mu hw

/-- In `A`, the braid relation (2) of Rouquier on `E_i E_j E_i 1_λ`: the two ways of crossing
the three strands differ by `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)`, to which the monomial
`c u^p v^q` of `Q i j` contributes `c` times the sum over `a < p` of
`x₁^a ; x₃^(p - 1 - a) ; x₂^q`; here `x₁`, `x₂`, `x₃` are the dots on the first, second and
third strand. -/
theorem A_cross_braid_sub (i j : I) (lam mu : X) (hw : lam + α i + α j + α i = mu) :
    onFstSnd (A.cross k α h Q i j (lam + α i)) hw ≫ onSndThd (A.cross k α h Q i i lam) _ ≫
        onFstSnd (A.cross k α h Q j i (lam + α i)) _ -
      onSndThd (A.cross k α h Q j i lam) hw ≫ onFstSnd (A.cross k α h Q i i (lam + α j)) _ ≫
        onSndThd (A.cross k α h Q i j lam) _ =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ a ∈ Finset.range (m 0),
        (End.of (onFst (A.dot k α h Q i (lam + α i + α j)) hw) ^ a) ≫
          (End.of (onThd (A.dot k α h Q i lam) hw) ^ (m 0 - 1 - a)) ≫
            (End.of (onSnd (A.dot k α h Q j (lam + α i)) hw) ^ m 1) :=
  cross_braid_sub (fun _ _ _ => Set.subset_union_left) i j lam mu hw

/-- In `U`, the braid relation on `E_i E_j E_i 1_λ`: the two ways of crossing the three strands
differ by `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)`, to which the monomial `c u^p v^q` of
`Q i j` contributes `c` times the sum over `a < p` of `x₁^a ; x₃^(p - 1 - a) ; x₂^q`; here
`x₁`, `x₂`, `x₃` are the dots on the first, second and third strand. -/
theorem U_cross_braid_sub (i j : I) (lam mu : X) (hw : lam + α i + α j + α i = mu) :
    onFstSnd (U.cross k α h Q c i j (lam + α i)) hw ≫ onSndThd (U.cross k α h Q c i i lam) _ ≫
        onFstSnd (U.cross k α h Q c j i (lam + α i)) _ -
      onSndThd (U.cross k α h Q c j i lam) hw ≫
        onFstSnd (U.cross k α h Q c i i (lam + α j)) _ ≫
          onSndThd (U.cross k α h Q c i j lam) _ =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ a ∈ Finset.range (m 0),
        (End.of (onFst (U.dot k α h Q c i (lam + α i + α j)) hw) ^ a) ≫
          (End.of (onThd (U.dot k α h Q c i lam) hw) ^ (m 0 - 1 - a)) ≫
            (End.of (onSnd (U.dot k α h Q c j (lam + α i)) hw) ^ m 1) :=
  cross_braid_sub (fun _ _ _ => Set.subset_union_left) i j lam mu hw

/-- In `A`, the braid relation of the nil Hecke algebra: when `Q i i = 0` the two ways of
crossing three strands of the same colour `i` agree, `τ E_i ; E_i τ ; τ E_i = E_i τ ; τ E_i ;
E_i τ` with `τ = τ_ii`. -/
theorem A_cross_braid_self (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + α i + α i + α i = mu) :
    onFstSnd (A.cross k α h Q i i (lam + α i)) hw ≫ onSndThd (A.cross k α h Q i i lam) _ ≫
        onFstSnd (A.cross k α h Q i i (lam + α i)) _ =
      onSndThd (A.cross k α h Q i i lam) hw ≫ onFstSnd (A.cross k α h Q i i (lam + α i)) _ ≫
        onSndThd (A.cross k α h Q i i lam) _ := by
  have h1 := A_cross_braid_sub k α h Q i i lam mu hw
  rw [hQ, MvPolynomial.support_zero, Finset.sum_empty] at h1
  exact sub_eq_zero.1 h1

/-- In `U`, the braid relation of the nil Hecke algebra: when `Q i i = 0` the two ways of
crossing three strands of the same colour `i` agree, `τ E_i ; E_i τ ; τ E_i = E_i τ ; τ E_i ;
E_i τ` with `τ = τ_ii`. -/
theorem U_cross_braid_self (i : I) (hQ : Q i i = 0) (lam mu : X)
    (hw : lam + α i + α i + α i = mu) :
    onFstSnd (U.cross k α h Q c i i (lam + α i)) hw ≫ onSndThd (U.cross k α h Q c i i lam) _ ≫
        onFstSnd (U.cross k α h Q c i i (lam + α i)) _ =
      onSndThd (U.cross k α h Q c i i lam) hw ≫
        onFstSnd (U.cross k α h Q c i i (lam + α i)) _ ≫
          onSndThd (U.cross k α h Q c i i lam) _ := by
  have h1 := U_cross_braid_sub k α h Q c i i lam mu hw
  rw [hQ, MvPolynomial.support_zero, Finset.sum_empty] at h1
  exact sub_eq_zero.1 h1

/-- The 1-morphism `F_i 1_{λ+α_i}` of `A`, which ends at the weight `λ`. -/
noncomputable abbrev A_down (i : I) (lam : X) : A.obj k α h Q (lam + α i) ⟶ A.obj k α h Q lam :=
  A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i))

/-- The 1-morphism `E_i F_i 1_{λ+α_i}` of `A`: first `F_i`, then `E_i`. -/
noncomputable abbrev A_EF (i : I) (lam : X) :
    A.obj k α h Q (lam + α i) ⟶ A.obj k α h Q (lam + α i) :=
  A_down k α h Q i lam ≫ A.E k α h Q i lam (lam + α i) rfl

/-- The 1-morphism `F_i E_i 1_λ` of `A`: first `E_i`, then `F_i`. -/
noncomputable abbrev A_FE (i : I) (lam : X) : A.obj k α h Q lam ⟶ A.obj k α h Q lam :=
  A.E k α h Q i lam (lam + α i) rfl ≫ A_down k α h Q i lam

/-- The 1-morphism `F_i 1_{λ+α_i}` of `U`, which ends at the weight `λ`. -/
noncomputable abbrev U_down (i : I) (lam : X) : U.obj k α h Q c (lam + α i) ⟶ U.obj k α h Q c lam :=
  U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))

/-- The 1-morphism `E_i F_i 1_{λ+α_i}` of `U`: first `F_i`, then `E_i`. -/
noncomputable abbrev U_EF (i : I) (lam : X) :
    U.obj k α h Q c (lam + α i) ⟶ U.obj k α h Q c (lam + α i) :=
  U_down k α h Q c i lam ≫ U.E k α h Q c i lam (lam + α i) rfl

/-- The 1-morphism `F_i E_i 1_λ` of `U`: first `E_i`, then `F_i`. -/
noncomputable abbrev U_FE (i : I) (lam : X) : U.obj k α h Q c lam ⟶ U.obj k α h Q c lam :=
  U.E k α h Q c i lam (lam + α i) rfl ≫ U_down k α h Q c i lam

/-- The counit `ε_{i,λ+α_i}` of `A` with its source `E_i F_i 1_{λ+α_i}` written as the composite
of `F_i 1_{λ+α_i}`, ending at the weight `λ`, followed by `E_i 1_λ`; this is the same 1-morphism
as the composite through the weight `λ + α_i - α_i` in the type of `KacMoody.A.counit`. -/
noncomputable abbrev A_counitTo (i : I) (lam : X) :
    A_EF k α h Q i lam ⟶ 𝟙 (A.obj k α h Q (lam + α i)) :=
  A.counit k α h Q i (lam + α i)

/-- The cap `ε_{i,λ+α_i}` of `U` with its source `E_i F_i 1_{λ+α_i}` written as the composite of
`F_i 1_{λ+α_i}`, ending at the weight `λ`, followed by `E_i 1_λ`. -/
noncomputable abbrev U_counitTo (i : I) (lam : X) :
    U_EF k α h Q c i lam ⟶ 𝟙 (U.obj k α h Q c (lam + α i)) :=
  U.counit k α h Q c i (lam + α i)

/-- The cup `η'_{i,λ+α_i}` of `U` with its target `E_i F_i 1_{λ+α_i}` written as the composite of
`F_i 1_{λ+α_i}`, ending at the weight `λ`, followed by `E_i 1_λ`. -/
noncomputable abbrev U_lunitTo (i : I) (lam : X) :
    𝟙 (U.obj k α h Q c (lam + α i)) ⟶ U_EF k α h Q c i lam :=
  U.lunit k α h Q c i (lam + α i)

/-- The sideways crossing `σ_ij` of `A`, from `E_i F_j 1_{λ + α_j}` to `F_j E_i 1_{λ + α_j}`:
the unit `η_{j,λ+α_i}`, then the crossing `τ_{ji,λ}`, then the counit `ε_{j,λ+α_j}`. -/
noncomputable def A_sideways (i j : I) (lam : X) :
    A.F k α h Q j (lam + α j) lam (add_sub_cancel_right lam (α j)) ≫ A.E k α h Q i lam (lam + α i)
        rfl ⟶
      (A.E k α h Q i (lam + α j) (lam + α j + α i) rfl ≫
        eqToHom (congrArg (A.obj k α h Q) (add_right_comm lam (α j) (α i)))) ≫
        A.F k α h Q j (lam + α i + α j) (lam + α i) (add_sub_cancel_right (lam + α i) (α j)) :=
  (ρ_ _).inv ≫ (_ ◁ A.unit k α h Q j (lam + α i)) ⊗≫
    (A.F k α h Q j (lam + α j) lam (add_sub_cancel_right lam (α j)) ◁ A.cross k α h Q j i lam ▷ A.F
        k α h Q j (lam + α i + α j) (lam + α i) (add_sub_cancel_right (lam + α i) (α j))) ⊗≫
    (A_counitTo k α h Q j lam ▷ _) ≫ (λ_ _).hom

/-- The sideways crossing `σ_ij` of `U`, from `E_i F_j 1_{λ + α_j}` to `F_j E_i 1_{λ + α_j}`:
the unit `η_{j,λ+α_i}`, then the crossing `τ_{ji,λ}`, then the counit `ε_{j,λ+α_j}`. -/
noncomputable def U_sideways (i j : I) (lam : X) :
    U.F k α h Q c j (lam + α j) lam (add_sub_cancel_right lam (α j)) ≫ U.E k α h Q c i lam (lam + α
        i) rfl ⟶
      (U.E k α h Q c i (lam + α j) (lam + α j + α i) rfl ≫
        eqToHom (congrArg (U.obj k α h Q c) (add_right_comm lam (α j) (α i)))) ≫
        U.F k α h Q c j (lam + α i + α j) (lam + α i) (add_sub_cancel_right (lam + α i) (α j)) :=
  (ρ_ _).inv ≫ (_ ◁ U.unit k α h Q c j (lam + α i)) ⊗≫
    (U.F k α h Q c j (lam + α j) lam (add_sub_cancel_right lam (α j)) ◁ U.cross k α h Q c j i lam ▷
        U.F k α h Q c j (lam + α i + α j) (lam + α i) (add_sub_cancel_right (lam + α i) (α j))) ⊗≫
    (U_counitTo k α h Q c j lam ▷ _) ≫ (λ_ _).hom

/-- In `A`, the sideways crossing `σ_ij` of two different colours is invertible: one of the
2-morphisms that Rouquier inverts. -/
theorem A_isIso_sideways (i j : I) (hij : i ≠ j) (lam : X) :
    IsIso (A_sideways k α h Q i j lam) :=
  isIso_sideways_of_invRel (fun _ _ _ => Set.subset_union_right) i j hij lam

/-- In `A`, the sideways crossing `σ_ii` at a weight `μ = λ + α_i` with `⟨h_i, μ⟩ = 0` is
invertible: there it is the map `ρ_{i,μ}` that Rouquier inverts. -/
theorem A_isIso_sideways_self (i : I) (lam : X) (hd : h i (lam + α i) = 0) :
    IsIso (A_sideways k α h Q i i lam) :=
  isIso_sideways_self_of_invRel (fun _ _ _ => Set.subset_union_right) i lam hd

/-- In `A`, at every weight `μ = λ + α_i` there are 2-morphisms `φ_n` from `1_μ` to
`E_i F_i 1_μ`, one for each `n < ⟨h_i, μ⟩`, dual to the counit preceded by dots on the strand
`E_i`: `φ_n ; x^m ; ε` is the identity of `1_μ` when `m = n` and zero when `m ≠ n`, and
`φ_n ; σ_ii = 0`. So `E_i F_i 1_μ` contains `⟨h_i, μ⟩` copies of `1_μ`, as the invertibility of
`ρ_{i,μ}` demands. -/
theorem A_exists_comp_dot_pow_comp_counit_eq_ite (i : I) (lam : X) :
    ∃ φ : Fin (h i (lam + α i)).toNat →
        (𝟙 (A.obj k α h Q (lam + α i)) ⟶
          A_EF k α h Q i lam),
      (∀ m n : Fin (h i (lam + α i)).toNat,
        φ n ≫ A_down k α h Q i lam ◁
            (End.of (A.dot k α h Q i lam) ^ (m : ℕ)) ≫ A.counit k α h Q i (lam + α i) =
          if m = n then 𝟙 _ else 0) ∧
      ∀ n, φ n ≫ A_sideways k α h Q i i lam = 0 :=
  exists_comp_dot_pow_comp_counit_eq_ite i lam

/-- In `A`, at every weight `λ` there are 2-morphisms `χ_n` from `F_i E_i 1_λ` to `1_λ`, one
for each `n < -⟨h_i, λ⟩`, dual to the unit followed by dots on the strand `E_i`: `η ; x^m ; χ_n`
is the identity of `1_λ` when `m = n` and zero when `m ≠ n`. -/
theorem A_exists_unit_comp_dot_pow_comp_eq_ite (i : I) (lam : X) :
    ∃ χ : Fin (-h i lam).toNat →
        (A_FE k α h Q i lam ⟶
            𝟙 (A.obj k α h Q lam)),
      ∀ m n : Fin (-h i lam).toNat,
        A.unit k α h Q i lam ≫ (End.of (A.dot k α h Q i lam) ^ (m : ℕ)) ▷
            A_down k α h Q i lam ≫ χ n =
          if m = n then 𝟙 _ else 0 :=
  exists_unit_comp_dot_pow_comp_eq_ite i lam

/-- In `A`, at a weight `μ = λ + α_i` with `⟨h_i, μ⟩ = 1` the map `ρ_{i,μ} = (σ_ii, ε_i)` from
`E_i F_i 1_μ` to the sum of `F_i E_i 1_μ` and `1_μ` has an inverse `(ψ, φ)`. -/
theorem A_exists_sideways_decomposition (i : I) (lam : X) (hd : h i (lam + α i) = 1) :
    ∃ (ψ : (A.E k α h Q i (lam + α i) (lam + α i + α i) rfl ≫
          eqToHom (congrArg (A.obj k α h Q) (add_right_comm lam (α i) (α i)))) ≫
          A_down k α h Q i (lam + α i) ⟶ A_EF k α h Q i lam)
      (φ : 𝟙 (A.obj k α h Q (lam + α i)) ⟶ A_EF k α h Q i lam),
      A_sideways k α h Q i i lam ≫ ψ + A_counitTo k α h Q i lam ≫ φ = 𝟙 _ ∧
        ψ ≫ A_sideways k α h Q i i lam = 𝟙 _ ∧ ψ ≫ A_counitTo k α h Q i lam = 0 ∧
        φ ≫ A_sideways k α h Q i i lam = 0 ∧ φ ≫ A_counitTo k α h Q i lam = 𝟙 _ :=
  exists_sideways_decomposition_of_invRel i lam hd

/-- In `A`, at every weight `μ = λ + α_i` the entries `ψ` and `φ_n` (`n < ⟨h_i, μ⟩`) of the inverse
of `ρ_{i,μ}` recover the identity of `E_i F_i 1_μ`: `σ_ii ; ψ + ∑_n x^n ; ε ; φ_n = 1`, for the same
`φ_n` that are dual to the `x^m ; ε`. -/
theorem A_exists_sideways_comp_add_sum_dot_pow_comp_counit_comp (i : I) (lam : X) :
    ∃ (ψ : (A.E k α h Q i (lam + α i) (lam + α i + α i) rfl ≫
          eqToHom (congrArg (A.obj k α h Q) (add_right_comm lam (α i) (α i)))) ≫
          A_down k α h Q i (lam + α i) ⟶ A_EF k α h Q i lam)
      (φ : Fin (h i (lam + α i)).toNat → (𝟙 (A.obj k α h Q (lam + α i)) ⟶ A_EF k α h Q i lam)),
      A_sideways k α h Q i i lam ≫ ψ + ∑ n : Fin (h i (lam + α i)).toNat,
          A_down k α h Q i lam ◁ (End.of (A.dot k α h Q i lam) ^ (n : ℕ)) ≫
            A_counitTo k α h Q i lam ≫ φ n = 𝟙 _ ∧
        ∀ m n : Fin (h i (lam + α i)).toNat,
          φ n ≫ A_down k α h Q i lam ◁ (End.of (A.dot k α h Q i lam) ^ (m : ℕ)) ≫
            A_counitTo k α h Q i lam = if m = n then 𝟙 _ else 0 :=
  exists_sideways_comp_add_sum_dot_pow_comp_counit_comp (fun _ _ _ => Set.subset_union_right) i lam

/-- The sideways crossing `σ_ii` of `A`, from `E_i F_i 1_{λ + α_i}` to `F_i E_i 1_{λ + α_i}`,
with its target written as `E_i 1_{λ + α_i}` followed by `F_i 1_{λ + 2α_i}`; this is the same
1-morphism as the target of `A_sideways`, whose identity 1-morphism is that of the equality
`λ + α_i + α_i = λ + α_i + α_i`. -/
noncomputable abbrev A_sidewaysSelf (i : I) (lam : X) :
    A_EF k α h Q i lam ⟶
      A_FE k α h Q i (lam + α i) :=
  A_sideways k α h Q i i lam

/-- The 2-morphism `η ; x^n` of `A` from `1_λ` to `F_i E_i 1_λ`: the cup `η_{i,λ}`, then `n`
dots on the strand `E_i 1_λ`. -/
noncomputable abbrev A_unitDotPow (i : I) (lam : X) (n : ℕ) :
    𝟙 (A.obj k α h Q lam) ⟶ A_FE k α h Q i lam :=
  A.unit k α h Q i lam ≫ (End.of (A.dot k α h Q i lam) ^ n) ▷ A_down k α h Q i lam

/-- In `A`, at every weight `μ = λ + α_i` there are 2-morphisms `ψ` from `F_i E_i 1_μ` to
`E_i F_i 1_μ` and `χ_n` from `F_i E_i 1_μ` to `1_μ`, one for each `n < -⟨h_i, μ⟩`, with
`ψ ; σ_ii + ∑_n χ_n ; η ; x^n = 1`, `σ_ii ; χ_n = 0`, `η ; x^n ; ψ = 0` and
`η ; x^m ; χ_n = δ_mn`, where `x^n` is `n` dots on the strand `E_i`, and with `σ_ii ; ψ = 1` when
`⟨h_i, μ⟩ ≤ 0`. So for `⟨h_i, μ⟩ ≤ 0` the map `ρ_{i,μ}` from the sum of `E_i F_i 1_μ` and
`-⟨h_i, μ⟩` copies of `1_μ` to `F_i E_i 1_μ` has a two-sided inverse, as Rouquier demands. -/
theorem A_exists_comp_sideways_add_sum_comp_unit_comp_dot_pow (i : I) (lam : X) :
    ∃ (ψ : A_FE k α h Q i (lam + α i) ⟶ A_EF k α h Q i lam)
      (χ : Fin (-h i (lam + α i)).toNat →
        (A_FE k α h Q i (lam + α i) ⟶ 𝟙 (A.obj k α h Q (lam + α i)))),
      ψ ≫ A_sidewaysSelf k α h Q i lam + ∑ n : Fin (-h i (lam + α i)).toNat,
          χ n ≫ A_unitDotPow k α h Q i (lam + α i) n = 𝟙 _ ∧
        (h i (lam + α i) ≤ 0 → A_sidewaysSelf k α h Q i lam ≫ ψ = 𝟙 _) ∧
        (∀ n, A_sidewaysSelf k α h Q i lam ≫ χ n = 0) ∧
        (∀ n : Fin (-h i (lam + α i)).toNat, A_unitDotPow k α h Q i (lam + α i) n ≫ ψ = 0) ∧
        ∀ m n : Fin (-h i (lam + α i)).toNat,
          A_unitDotPow k α h Q i (lam + α i) m ≫ χ n = if m = n then 𝟙 _ else 0 :=
  (exists_comp_sideways_add_sum_comp_unit_comp_dot_pow i lam).imp fun _ =>
    Exists.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun n => (Category.assoc _ _ _).trans (h.2.2.2.1 n),
      fun m n => (Category.assoc _ _ _).trans (h.2.2.2.2 m n)⟩

/-- In `A`, at a weight `μ = λ + α_i` with `⟨h_i, μ⟩ = -1` the map `ρ_{i,μ} = (σ_ii, η_i)` from
the sum of `E_i F_i 1_μ` and `1_μ` to `F_i E_i 1_μ` has an inverse `(ψ, χ)`. -/
theorem A_exists_sideways_decomposition_neg (i : I) (lam : X) (hd : h i (lam + α i) = -1) :
    ∃ (ψ : A_FE k α h Q i (lam + α i) ⟶
        A_EF k α h Q i lam)
      (χ : A_FE k α h Q i (lam + α i) ⟶
            𝟙 (A.obj k α h Q (lam + α i))),
      ψ ≫ A_sidewaysSelf k α h Q i lam + χ ≫ A.unit k α h Q i (lam + α i) = 𝟙 _ ∧
        A_sidewaysSelf k α h Q i lam ≫ ψ = 𝟙 _ ∧ A_sidewaysSelf k α h Q i lam ≫ χ = 0 ∧
        A.unit k α h Q i (lam + α i) ≫ ψ = 0 ∧ A.unit k α h Q i (lam + α i) ≫ χ = 𝟙 _ :=
  exists_sideways_decomposition_of_invRel_neg i lam hd

/-- In `U`, the sideways crossing `σ_ij` of two different colours is invertible. -/
theorem U_isIso_sideways (i j : I) (hij : i ≠ j) (lam : X) :
    IsIso (U_sideways k α h Q c i j lam) :=
  isIso_sideways_of_extendedRel (fun _ _ _ => Set.subset_union_right) i j hij lam

/-- In `U`, the sideways crossing `σ_ii` at a weight `μ = λ + α_i` with `⟨h_i, μ⟩ = 0` is
invertible. -/
theorem U_isIso_sideways_self (i : I) (lam : X) (hd : h i (lam + α i) = 0) :
    IsIso (U_sideways k α h Q c i i lam) :=
  isIso_sideways_self_of_extendedRel (fun _ _ _ => Set.subset_union_right) i lam hd

/-- In `U`, at a weight `μ = λ + α_i` with `⟨h_i, μ⟩ = 1` the identity of `E_i F_i 1_μ` is the
sum of `σ_ii ; ψ`, for a left inverse `ψ` of `σ_ii`, and of the counit `ε` followed by the unit
`η'` of the second duality, divided by the bubble parameter `c μ i`. -/
theorem U_exists_sideways_decomposition (i : I) (lam : X) (hd : h i (lam + α i) = 1) :
    ∃ ψ : (U.E k α h Q c i (lam + α i) (lam + α i + α i) rfl ≫
          eqToHom (congrArg (U.obj k α h Q c) (add_right_comm lam (α i) (α i)))) ≫
          U_down k α h Q c i (lam + α i) ⟶
              U_EF k α h Q c i lam,
      U_sideways k α h Q c i i lam ≫ ψ + (((c (lam + α i) i)⁻¹ : kˣ) : k) •
          (U_counitTo k α h Q c i lam ≫ U_lunitTo k α h Q c i lam) = 𝟙 _ ∧
        ψ ≫ U_sideways k α h Q c i i lam = 𝟙 _ :=
  exists_sideways_decomposition_of_extendedRel (fun _ _ _ => Set.subset_union_right) i lam hd

/-- The sideways crossing `σ_ii` of `U`, from `E_i F_i 1_{λ + α_i}` to `F_i E_i 1_{λ + α_i}`,
with its target written as `E_i 1_{λ + α_i}` followed by `F_i 1_{λ + 2α_i}`; this is the same
1-morphism as the target of `U_sideways`, whose identity 1-morphism is that of the equality
`λ + α_i + α_i = λ + α_i + α_i`. -/
noncomputable abbrev U_sidewaysSelf (i : I) (lam : X) :
    U_EF k α h Q c i lam ⟶
      U_FE k α h Q c i (lam + α i) :=
  U_sideways k α h Q c i i lam

/-- The 2-morphism `x^n ; ε` of `U` from `E_i F_i 1_μ` to `1_μ`, for `μ = λ + α_i`: `n` dots on
the strand `E_i 1_λ`, then the cap `ε_{i,μ}`. For `n < ⟨h_i, μ⟩` these are the entries of
Rouquier's map `ρ_{i,μ}` beside `σ_ii`. -/
noncomputable abbrev U_dotPowCounit (i : I) (lam : X) (n : ℕ) :
    U_EF k α h Q c i lam ⟶ 𝟙 (U.obj k α h Q c (lam + α i)) :=
  U_down k α h Q c i lam ◁
      (End.of (U.dot k α h Q c i lam) ^ n) ≫ U_counitTo k α h Q c i lam

/-- The 2-morphism `η ; x^n` of `U` from `1_λ` to `F_i E_i 1_λ`: the cup `η_{i,λ}`, then `n`
dots on the strand `E_i 1_λ`. For `n < -⟨h_i, λ⟩` these are the entries of Rouquier's map
`ρ_{i,λ}` beside `σ_ii`. -/
noncomputable abbrev U_unitDotPow (i : I) (lam : X) (n : ℕ) :
    𝟙 (U.obj k α h Q c lam) ⟶ U_FE k α h Q c i lam :=
  U.unit k α h Q c i lam ≫ (End.of (U.dot k α h Q c i lam) ^ n) ▷
    U_down k α h Q c i lam

/-- The extended `sl_2` relations of `U` at every weight `μ = λ + α_i`, on the side of
`E_i F_i 1_μ`: there are 2-morphisms `ψ` from `F_i E_i 1_μ` to `E_i F_i 1_μ` and `φ_n` from `1_μ`
to `E_i F_i 1_μ`, one for each `n < ⟨h_i, μ⟩`, with `σ_ii ; ψ + ∑_n x^n ; ε ; φ_n = 1` and
`φ_n ; x^m ; ε = δ_mn`, and with `ψ ; σ_ii = 1` when `⟨h_i, μ⟩ ≥ 0`. So for `⟨h_i, μ⟩ ≥ 0` the
1-morphism `E_i F_i 1_μ` is the sum of `F_i E_i 1_μ` and `⟨h_i, μ⟩` copies of `1_μ`; the
remaining products `ψ ; x^n ; ε` and `φ_n ; σ_ii` are then zero by these equations. -/
theorem U_exists_sideways_comp_add_sum_dotPowCounit_comp (i : I) (lam : X) :
    ∃ (ψ : U_FE k α h Q c i (lam + α i) ⟶
        U_EF k α h Q c i lam)
      (φ : Fin (h i (lam + α i)).toNat → (𝟙 (U.obj k α h Q c (lam + α i)) ⟶
        U_EF k α h Q c i lam)),
      U_sidewaysSelf k α h Q c i lam ≫ ψ + ∑ n : Fin (h i (lam + α i)).toNat,
          U_dotPowCounit k α h Q c i lam n ≫ φ n = 𝟙 _ ∧
        (0 ≤ h i (lam + α i) → ψ ≫ U_sidewaysSelf k α h Q c i lam = 𝟙 _) ∧
        ∀ m n : Fin (h i (lam + α i)).toNat,
          φ n ≫ U_dotPowCounit k α h Q c i lam m = if m = n then 𝟙 _ else 0 := by
  obtain ⟨ψ, φ, h1, h2, -, -, h5⟩ :=
    U.exists_inverse_EF k α h Q c i lam _ (sideways_eq_cell i i lam)
  refine ⟨ψ, φ, Eq.trans ?_ h1, h2, h5⟩
  exact congrArg (fun t => _ + t) (Finset.sum_congr rfl fun n _ => Category.assoc _ _ _)

/-- The extended `sl_2` relations of `U` at every weight `μ = λ + α_i`, on the side of
`F_i E_i 1_μ`: there are 2-morphisms `ψ` from `F_i E_i 1_μ` to `E_i F_i 1_μ` and `χ_n` from
`F_i E_i 1_μ` to `1_μ`, one for each `n < -⟨h_i, μ⟩`, with `ψ ; σ_ii + ∑_n χ_n ; η ; x^n = 1` and
`η ; x^m ; χ_n = δ_mn`, and with `σ_ii ; ψ = 1` when `⟨h_i, μ⟩ ≤ 0`. So for `⟨h_i, μ⟩ ≤ 0` the
1-morphism `F_i E_i 1_μ` is the sum of `E_i F_i 1_μ` and `-⟨h_i, μ⟩` copies of `1_μ`; the
remaining products `σ_ii ; χ_n` and `η ; x^n ; ψ` are then zero by these equations. -/
theorem U_exists_comp_sideways_add_sum_comp_unitDotPow (i : I) (lam : X) :
    ∃ (ψ : U_FE k α h Q c i (lam + α i) ⟶
        U_EF k α h Q c i lam)
      (χ : Fin (-h i (lam + α i)).toNat →
        (U_FE k α h Q c i (lam + α i) ⟶
            𝟙 (U.obj k α h Q c (lam + α i)))),
      ψ ≫ U_sidewaysSelf k α h Q c i lam + ∑ n : Fin (-h i (lam + α i)).toNat,
          χ n ≫ U_unitDotPow k α h Q c i (lam + α i) n = 𝟙 _ ∧
        (h i (lam + α i) ≤ 0 → U_sidewaysSelf k α h Q c i lam ≫ ψ = 𝟙 _) ∧
        ∀ m n : Fin (-h i (lam + α i)).toNat,
          U_unitDotPow k α h Q c i (lam + α i) m ≫ χ n = if m = n then 𝟙 _ else 0 := by
  obtain ⟨ψ, χ, h1, h2, -, -, h5⟩ :=
    U.exists_inverse_FE k α h Q c i lam _ (sidewaysSelf_eq_cell i lam)
  exact ⟨ψ, χ, h1, h2, fun m n => (Category.assoc _ _ _).trans (h5 m n)⟩

/-- In `U`, the dot is cyclic: the two endomorphisms of `F_i 1_{λ + α_i}` obtained from the dot
on `E_i 1_λ` by means of the unit and counit `η`, `ε` and by means of `η'`, `ε'` agree. -/
theorem U_dot_cyclic (i : I) (lam : X) :
    (ρ_ (U_down k α h Q c i lam)).inv ≫ U_down k α h Q c i lam ◁ U.unit k α h Q c i lam ≫
        U_down k α h Q c i lam ◁ U.dot k α h Q c i lam ▷
            U_down k α h Q c i lam ⊗≫
        U_counitTo k α h Q c i lam ▷ U_down k α h Q c i lam ≫ (λ_ _).hom =
      (λ_ _).inv ≫ U_lunitTo k α h Q c i lam ▷ U_down k α h Q c i lam ≫
        (U_down k α h Q c i lam ◁ U.dot k α h Q c i lam) ▷
            U_down k α h Q c i lam ⊗≫
        U_down k α h Q c i lam ◁ U.lcounit k α h Q c i lam
            ≫ (ρ_ _).hom :=
  dot_cyclic (fun _ _ _ => Set.subset_union_right) i lam

/-- In `U`, the crossing is cyclic: the two 2-morphisms from `F_i F_j 1_ν` to `F_j F_i 1_ν`,
with `ν = λ + α_i + α_j`, obtained from the crossing `τ_ij` on `E_i E_j 1_λ` by means of the
units and counits `η`, `ε` and by means of `η'`, `ε'` agree. -/
theorem U_cross_cyclic (i j : I) (lam nu : X) (hw : lam + α i + α j = nu) :
    rightMate (U.cross k α h Q c i j lam) hw = leftMate (U.cross k α h Q c i j lam) hw :=
  cross_cyclic (fun _ _ _ => Set.subset_union_right) i j lam nu hw

/-- In `U`, a clockwise bubble of colour `i` with `m` dots in a region `μ = λ + α_i` is zero
when `m < ⟨h_i, μ⟩ - 1`: the cup `η'`, then `m` dots on the strand `E_i 1_λ`, then the cap
`ε`. -/
theorem U_lunit_comp_dot_pow_comp_counit_eq_zero (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) < h i (lam + α i) - 1) :
    U_lunitTo k α h Q c i lam ≫
        U_down k α h Q c i lam ◁
          (End.of (U.dot k α h Q c i lam) ^ m) ≫ U_counitTo k α h Q c i lam = 0 :=
  lunit_comp_dot_pow_comp_counit_eq_zero (fun _ _ _ => Set.subset_union_right) i lam m hd

/-- In `U`, the clockwise bubble of colour `i` with `m = ⟨h_i, μ⟩ - 1` dots in a region
`μ = λ + α_i` is the scalar `c μ i`. -/
theorem U_lunit_comp_dot_pow_comp_counit (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) = h i (lam + α i) - 1) :
    U_lunitTo k α h Q c i lam ≫
        U_down k α h Q c i lam ◁
          (End.of (U.dot k α h Q c i lam) ^ m) ≫ U_counitTo k α h Q c i lam =
      (c (lam + α i) i : k) • 𝟙 _ :=
  lunit_comp_dot_pow_comp_counit (fun _ _ _ => Set.subset_union_right) i lam m hd

/-- In `U`, a counterclockwise bubble of colour `i` with `m` dots in a region `λ` is zero when
`m < -⟨h_i, λ⟩ - 1`: the cup `η`, then `m` dots on the strand `E_i 1_λ`, then the cap `ε'`. -/
theorem U_unit_comp_dot_pow_comp_lcounit_eq_zero (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) < -h i lam - 1) :
    U.unit k α h Q c i lam ≫
        (End.of (U.dot k α h Q c i lam) ^ m) ▷
          U_down k α h Q c i lam ≫
        U.lcounit k α h Q c i lam = 0 :=
  unit_comp_dot_pow_comp_lcounit_eq_zero (fun _ _ _ => Set.subset_union_right) i lam m hd

/-- In `U`, the counterclockwise bubble of colour `i` with `m = -⟨h_i, λ⟩ - 1` dots in a region
`λ` is the inverse of the scalar `c λ i`. -/
theorem U_unit_comp_dot_pow_comp_lcounit (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) = -h i lam - 1) :
    U.unit k α h Q c i lam ≫
        (End.of (U.dot k α h Q c i lam) ^ m) ▷
          U_down k α h Q c i lam ≫
        U.lcounit k α h Q c i lam = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 _ :=
  unit_comp_dot_pow_comp_lcounit (fun _ _ _ => Set.subset_union_right) i lam m hd

/-- In `U`, the cup `η'` divided by the bubble parameter `c μ i` makes the clockwise bubble of
degree zero, with `⟨h_i, μ⟩ - 1` dots in a region `μ = λ + α_i`, the identity of `1_μ`: the
normalisation of Khovanov and Lauda, in which the bubbles of degree zero are `1`, is that of
the rescaled cups and caps. -/
theorem U_inv_smul_lunit_comp_dot_pow_comp_counit (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) = h i (lam + α i) - 1) :
    ((((c (lam + α i) i)⁻¹ : kˣ) : k) • U_lunitTo k α h Q c i lam) ≫
        U_down k α h Q c i lam ◁
          (End.of (U.dot k α h Q c i lam) ^ m) ≫ U_counitTo k α h Q c i lam = 𝟙 _ := by
  rw [Linear.smul_comp, U_lunit_comp_dot_pow_comp_counit k α h Q c i lam m hd, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- In `U`, the cap `ε'` multiplied by the bubble parameter `c λ i` makes the counterclockwise
bubble of degree zero, with `-⟨h_i, λ⟩ - 1` dots in a region `λ`, the identity of `1_λ`. -/
theorem U_unit_comp_dot_pow_comp_smul_lcounit (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) = -h i lam - 1) :
    U.unit k α h Q c i lam ≫
        (End.of (U.dot k α h Q c i lam) ^ m) ▷
          U_down k α h Q c i lam ≫
        ((c lam i : k) • U.lcounit k α h Q c i lam) = 𝟙 _ := by
  rw [Linear.comp_smul, Linear.comp_smul, U_unit_comp_dot_pow_comp_lcounit k α h Q c i lam m hd,
    smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The fake counterclockwise bubbles invert the series of the clockwise bubbles modulo the
relations of `U`: in a region with `⟨h_i, λ⟩ = d ≥ 0` the coefficient of `t ^ n` in the product
of the two series lies in the ideal of the relations for `1 ≤ n ≤ d`, whatever the parameters. -/
theorem U_sum_ccwBubble_mul_cwBubble_mem_ideal (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (n : ℕ) (hn0 : n ≠ 0) (hn : n ≤ d) :
    ∑ b ∈ Finset.range (n + 1), ccwBubble k α h c lam i b * cwBubble k α h c lam i (n - b) ∈
      U.rel α h k Q c lam [] [] := by
  have hcw : ∀ a < n + 1, cwBubble k α h c lam i (n - a) =
      bubbleCW k α lam i (d - 1 + (n - a)) := fun a _ => by
    rw [cwBubble, if_pos (by omega)]
    congr 1
    omega
  have hmem := extendedRel_mem_ideal (R := fun lam x y => coreRel k α Q lam x y ∪
    extendedRel k α h c lam x y) (fun _ _ _ => Set.subset_union_right) (lam := lam) (x := [])
    (y := []) (ρ := bubbleCW k α lam i (d - 1) - algebraMap k _ (c lam i : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, d - 1, by omega, rfl, rfl, rfl⟩))))))
  have key : ∑ a ∈ Finset.range (n + 1),
      ccwBubble k α h c lam i a * cwBubble k α h c lam i (n - a) =
      ccwBubble k α h c lam i n *
        (bubbleCW k α lam i (d - 1) - algebraMap k _ (c lam i : k)) := by
    rw [Finset.sum_range_succ, hcw n (by omega), Nat.sub_self, Nat.add_zero, mul_sub,
      Finset.sum_congr rfl fun a ha => by rw [hcw a (by have := Finset.mem_range.1 ha; omega)],
      ← Algebra.commutes, ← Algebra.smul_def]
    conv_rhs => arg 2; rw [ccwBubble_eq_neg_smul_sum k α h c lam i d hd hn0 hn]
    rw [smul_neg, smul_smul, Units.mul_inv, one_smul, sub_neg_eq_add, add_comm]
  rw [key]
  exact mul_mem_ideal_of_mem_cells' (ccwBubble_mem_cells h c lam i n) hmem

/-- In `U` the coefficient of `t ^ n` in the product of the series of the counterclockwise and
of the clockwise bubbles of a region with `⟨h_i, λ⟩ = d ≥ 0` is zero for `1 ≤ n ≤ d`. -/
theorem U_sum_ccwBubble_mul_cwBubble_eq_zero (i : I) {a : U k α h Q c} (d : ℕ)
    (hd : h i a.as = d) (n : ℕ) (hn0 : n ≠ 0) (hn : n ≤ d) (f : a ⟶ a) (hf : f.1 = [])
    (hm : ∑ b ∈ Finset.range (n + 1),
        ccwBubble k α h c a.as i b * cwBubble k α h c a.as i (n - b) ∈
          cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f.1) :
    cell f f _ hm = (0 : f ⟶ f) := by
  refine cell_eq_zero_iff.2 ?_
  rw [hf]
  exact U_sum_ccwBubble_mul_cwBubble_mem_ideal k α h Q c i a.as d hd n hn0 hn

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The fake clockwise bubbles invert the series of the counterclockwise bubbles modulo the
relations of `U`: in a region with `⟨h_i, λ⟩ = -d ≤ 0` the coefficient of `t ^ n` in the product
of the two series lies in the ideal of the relations for `1 ≤ n ≤ d`, whatever the parameters. -/
theorem U_sum_cwBubble_mul_ccwBubble_mem_ideal (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (n : ℕ) (hn0 : n ≠ 0) (hn : n ≤ d) :
    ∑ b ∈ Finset.range (n + 1), cwBubble k α h c lam i b * ccwBubble k α h c lam i (n - b) ∈
      U.rel α h k Q c lam [] [] := by
  have hcw : ∀ a < n + 1, ccwBubble k α h c lam i (n - a) =
      bubbleCCW k α lam i (d - 1 + (n - a)) := fun a _ => by
    rw [ccwBubble, if_pos (by omega)]
    congr 1
    omega
  have hmem := extendedRel_mem_ideal (R := fun lam x y => coreRel k α Q lam x y ∪
    extendedRel k α h c lam x y) (fun _ _ _ => Set.subset_union_right) (lam := lam) (x := [])
    (y := []) (ρ := bubbleCCW k α lam i (d - 1) - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, d - 1, by omega, rfl, rfl, rfl⟩))))))))
  have key : ∑ a ∈ Finset.range (n + 1),
      cwBubble k α h c lam i a * ccwBubble k α h c lam i (n - a) =
      cwBubble k α h c lam i n *
        (bubbleCCW k α lam i (d - 1) - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) := by
    rw [Finset.sum_range_succ, hcw n (by omega), Nat.sub_self, Nat.add_zero, mul_sub,
      Finset.sum_congr rfl fun a ha => by rw [hcw a (by have := Finset.mem_range.1 ha; omega)],
      ← Algebra.commutes, ← Algebra.smul_def]
    conv_rhs => arg 2; rw [cwBubble_eq_neg_smul_sum k α h c lam i d hd hn0 hn]
    rw [smul_neg, smul_smul, Units.inv_mul, one_smul, sub_neg_eq_add, add_comm]
  rw [key]
  exact mul_mem_ideal_of_mem_cells' (cwBubble_mem_cells h c lam i n) hmem

/-- In `U` the coefficient of `t ^ n` in the product of the series of the clockwise and
of the counterclockwise bubbles of a region with `⟨h_i, λ⟩ = -d ≤ 0` is zero for `1 ≤ n ≤ d`. -/
theorem U_sum_cwBubble_mul_ccwBubble_eq_zero (i : I) {a : U k α h Q c} (d : ℕ)
    (hd : h i a.as = -d) (n : ℕ) (hn0 : n ≠ 0) (hn : n ≤ d) (f : a ⟶ a) (hf : f.1 = [])
    (hm : ∑ b ∈ Finset.range (n + 1),
        cwBubble k α h c a.as i b * ccwBubble k α h c a.as i (n - b) ∈
          cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f.1) :
    cell f f _ hm = (0 : f ⟶ f) := by
  refine cell_eq_zero_iff.2 ?_
  rw [hf]
  exact U_sum_cwBubble_mul_ccwBubble_mem_ideal k α h Q c i a.as d hd n hn0 hn

/-- In `U` the sideways crossings `σ_ij` and `σ'_ij` of two different colours are inverse to each
other with coefficient one: in this normalisation the mixed relations have no scalars. -/
theorem U_cell_sigma_comp_cell_sigma' (i j : I) (hij : i ≠ j) {a b : U k α h Q c} (f g : a ⟶ b)
    (hf : f.1 = [(1, i), (-1, j)]) (hg : g.1 = [(-1, j), (1, i)])
    (hs : sigma k α a.as i j ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 g.1)
    (hs' : sigma' k α a.as i j ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as g.1 f.1) :
    ∀ (x : f ⟶ g) (y : g ⟶ f), x = cell f g _ hs → y = cell g f _ hs' →
      x ≫ y = 𝟙 f ∧ y ≫ x = 𝟙 g := by
  rintro x y rfl rfl
  constructor
  · refine cell_eq_cell_iff.2 ?_
    show sigma k α a.as i j * sigma' k α a.as i j - 1 ∈ _
    rw [hf]
    exact extendedRel_mem_ideal (fun _ _ _ => Set.subset_union_right)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))
  · refine cell_eq_cell_iff.2 ?_
    show sigma' k α a.as i j * sigma k α a.as i j - 1 ∈ _
    rw [hg]
    exact extendedRel_mem_ideal (fun _ _ _ => Set.subset_union_right)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))

end Specific

section Generation

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The `E_i` and the `F_i` generate the 1-morphisms of `A`: a property of 1-morphisms that
holds for the identities and persists on composing with an `E_i` or with an `F_i` holds for every
1-morphism. -/
theorem A_hom_induction (P : ∀ a b : X, (A.obj k α h Q a ⟶ A.obj k α h Q b) → Prop)
    (h_id : ∀ a, P a a (𝟙 _))
    (h_E : ∀ (a b c : X) (f : A.obj k α h Q a ⟶ A.obj k α h Q b) (i : I) (hw : b + α i = c),
      P a b f → P a c (f ≫ A.E k α h Q i b c hw))
    (h_F : ∀ (a b c : X) (f : A.obj k α h Q a ⟶ A.obj k α h Q b) (i : I) (hw : b - α i = c),
      P a b f → P a c (f ≫ A.F k α h Q i b c hw))
    (a b : X) (f : A.obj k α h Q a ⟶ A.obj k α h Q b) : P a b f := by
  suffices key : ∀ (w : List (Letter I)) (b : X) (hw : wordAct (act α) w a = b),
      P a b (homMk w hw) from key f.1 b f.2
  intro w
  induction w with
  | nil => intro b hw; obtain rfl : a = b := hw; exact h_id a
  | cons l w ih =>
    intro b hw
    obtain ⟨s, i⟩ := l
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hb : wordAct (act α) w a + α i = b := (act_one (α := α) i _).symm.trans hw
      exact h_E a _ b _ i hb (ih _ rfl)
    · have hb : wordAct (act α) w a - α i = b := (act_neg_one (α := α) i _).symm.trans hw
      exact h_F a _ b _ i hb (ih _ rfl)

/-- The `E_i` and the `F_i` generate the 1-morphisms of `U`, one pair for every colour, also where
colours share a root. -/
theorem U_hom_induction (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
    (P : ∀ a b : X, (U.obj k α h Q c a ⟶ U.obj k α h Q c b) → Prop)
    (h_id : ∀ a, P a a (𝟙 _))
    (h_E : ∀ (a b d : X) (f : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (i : I) (hw : b + α i = d),
      P a b f → P a d (f ≫ U.E k α h Q c i b d hw))
    (h_F : ∀ (a b d : X) (f : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (i : I) (hw : b - α i = d),
      P a b f → P a d (f ≫ U.F k α h Q c i b d hw))
    (a b : X) (f : U.obj k α h Q c a ⟶ U.obj k α h Q c b) : P a b f := by
  suffices key : ∀ (w : List (Letter I)) (b : X) (hw : wordAct (act α) w a = b),
      P a b (homMk w hw) from key f.1 b f.2
  intro w
  induction w with
  | nil => intro b hw; obtain rfl : a = b := hw; exact h_id a
  | cons l w ih =>
    intro b hw
    obtain ⟨s, i⟩ := l
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hb : wordAct (act α) w a + α i = b := (act_one (α := α) i _).symm.trans hw
      exact h_E a _ b _ i hb (ih _ rfl)
    · have hb : wordAct (act α) w a - α i = b := (act_neg_one (α := α) i _).symm.trans hw
      exact h_F a _ b _ i hb (ih _ rfl)

/-- For linearly independent simple roots, as those of a root datum, `E_i 1_λ` is the only
1-morphism of `A` from `λ` to `λ + α_i` with at most one letter, and `F_i 1_{λ + α_i}` the only one
back: no other colour and no other sign fits. -/
theorem A_length_one_eq_E_or_F (hα : LinearIndependent ℤ α) (i : I) (lam : X) :
    (∀ f : A.obj k α h Q lam ⟶ A.obj k α h Q (lam + α i),
      f.1.length ≤ 1 → f = A.E k α h Q i lam (lam + α i) rfl) ∧
    ∀ f : A.obj k α h Q (lam + α i) ⟶ A.obj k α h Q lam,
      f.1.length ≤ 1 → f = A_down k α h Q i lam := by
  have hinj : Function.Injective α := hα.injective
  have hadd : ∀ i j, α i + α j ≠ 0 := by
    intro i j e
    have h0 := linearIndependent_iff.1 hα (Finsupp.single i 1 + Finsupp.single j 1)
      (by simpa using e)
    have := congrArg (fun d => d i) h0
    by_cases hij : j = i <;> simp [hij] at this
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩ <;> obtain ⟨w, hw⟩ := f <;>
    rcases w with _ | ⟨⟨s, j⟩, _ | ⟨l, w⟩⟩
  · simp [wordAct, A.obj, hα.ne_zero] at hw
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [wordAct, A.obj, act_one, act_neg_one] at hw
    · obtain rfl := hinj hw
      rfl
    · refine absurd ?_ (hadd i j)
      rw [← sub_eq_zero.2 hw.symm]
      abel
  · simp at hf
  · simp [wordAct, A.obj, hα.ne_zero] at hw
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [wordAct, A.obj, act_one, act_neg_one] at hw
    · refine absurd ?_ (hadd i j)
      rw [← sub_eq_zero.2 hw]
      abel
    · obtain rfl : i = j := hinj (sub_eq_zero.1
        (show α i - α j = 0 by rw [← sub_eq_zero.2 hw]; abel))
      rfl
  · simp at hf

end Generation

section Compatibility

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)

/-- The parameters of Khovanov and Lauda are compatible: for a Cartan datum with
`⟨h_i, α_j⟩ = a_ij`, the bubble parameters `1` are compatible with the matrix
`KacMoody.standardDatum`, whose coefficients `t_ij` are `1`. -/
theorem isBubbleCompatible_standardDatum_one (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) :
    IsBubbleCompatible α h (standardDatum k C) (fun _ _ => 1) :=
  isBubbleCompatible_standardDatum C k hα

end Compatibility

section Cartan

variable (k : Type w) [CommRing k] (C : QuantumGroup.CartanDatum I) (α : I → X)
  (h : I → X →+ ℤ) (c : X → I → kˣ)

/-- A sum over the monomials of the polynomial `1` is the term of the monomial `1`. -/
theorem sum_support_one {M : Type*} [AddCommMonoid M] [Module k M] (f : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ (1 : MvPolynomial (Fin 2) k).support, (1 : MvPolynomial (Fin 2) k).coeff m • f m =
      f 0 := by
  have h := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := 0) (r := 1)
    (b := fun m a => a • f m) (by simp)
  rw [MvPolynomial.sum_def] at h
  simpa using h

/-- A sum over the monomials of `u ^ a + v ^ b` has the two terms of `u ^ a` and `v ^ b`. -/
theorem sum_support_pow_add_pow {M : Type*} [AddCommMonoid M] [Module k M] (a b : ℕ)
    (f : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k).support,
      (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k).coeff m • f m =
      f (Finsupp.single 0 a) + f (Finsupp.single 1 b) := by
  rw [← MvPolynomial.sum_def (b := fun m r => r • f m)]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  have h1 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 0 a)
    (r := 1) (b := fun m a => a • f m) (by simp)
  have h2 := MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := Finsupp.single 1 b)
    (r := 1) (b := fun m a => a • f m) (by simp)
  simp only [one_smul] at h1 h2
  rw [← h1, ← h2]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])

/-- The matrix `Q` of Khovanov and Lauda for a Cartan datum satisfies the standing assumptions
of Rouquier on `Q`: it vanishes on the diagonal, and exchanging the two colours exchanges the
two variables. -/
theorem standardDatum_self_and_swap (i j : I) :
    standardDatum k C i i = 0 ∧
      standardDatum k C j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (standardDatum k C i j) := by
  refine ⟨by simp [standardDatum], ?_⟩
  by_cases hij : i = j
  · subst hij
    simp [standardDatum]
  · have hji : j ≠ i := fun e => hij e.symm
    have h0 : C.cartan j i = 0 ↔ C.cartan i j = 0 := by
      have hs := C.symm i j
      have hi := C.d_pos i
      have hj := C.d_pos j
      constructor
      · intro e
        rw [e, mul_zero] at hs
        rcases mul_eq_zero.1 hs with h1 | h1
        · omega
        · exact h1
      · intro e
        rw [e, mul_zero] at hs
        rcases mul_eq_zero.1 hs.symm with h1 | h1
        · omega
        · exact h1
    by_cases hc : C.cartan i j = 0
    · simp [standardDatum, hij, hji, hc, h0.2 hc]
    · simp [standardDatum, hij, hji, hc, mt h0.1 hc, add_comm]

/-- In `A` for a Cartan datum and the matrix `Q` of Khovanov and Lauda, the double crossing of
two strands of orthogonal colours `i ≠ j`, `a_ij = 0`, is the identity of `E_i E_j 1_λ`. -/
theorem A_cross_comp_cross_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (lam : X) :
    A.cross k α h (standardDatum k C) i j lam ≫
        (A.cross k α h (standardDatum k C) j i lam ▷ eqToHom _) ≫
        eqToHom (show ((A.E k α h (standardDatum k C) j lam (lam + α j) rfl ≫
            A.E k α h (standardDatum k C) i (lam + α j) (lam + α j + α i) rfl) ≫ eqToHom _) ≫
              eqToHom _ =
          A.E k α h (standardDatum k C) j lam (lam + α j) rfl ≫
            A.E k α h (standardDatum k C) i (lam + α j) (lam + α j + α i) rfl from
              Subtype.ext (by simp)) =
      𝟙 _ := by
  rw [A_cross_comp_cross_of_symm (hQ := fun i j => (standardDatum_self_and_swap k C j i).2),
    show standardDatum k C i j = 1 by simp [standardDatum, hij, h0],
    sum_support_one]
  simp [End.one_def]

/-- In `A` for a Cartan datum and the matrix `Q` of Khovanov and Lauda, the double crossing of
two strands of colours `i ≠ j` that are not orthogonal is the sum of `-a_ij` dots on the strand
`E_i` and `-a_ji` dots on the strand `E_j`. -/
theorem A_cross_comp_cross_of_cartan_ne_zero {i j : I} (hij : i ≠ j) (h0 : C.cartan i j ≠ 0)
    (lam : X) :
    A.cross k α h (standardDatum k C) i j lam ≫
        (A.cross k α h (standardDatum k C) j i lam ▷ eqToHom _) ≫
        eqToHom (show ((A.E k α h (standardDatum k C) j lam (lam + α j) rfl ≫
            A.E k α h (standardDatum k C) i (lam + α j) (lam + α j + α i) rfl) ≫ eqToHom _) ≫
              eqToHom _ =
          A.E k α h (standardDatum k C) j lam (lam + α j) rfl ≫
            A.E k α h (standardDatum k C) i (lam + α j) (lam + α j + α i) rfl from
              Subtype.ext (by simp)) =
      End.of (A.E k α h (standardDatum k C) j lam (lam + α j) rfl ◁
          A.dot k α h (standardDatum k C) i (lam + α j)) ^ (-C.cartan i j).toNat +
        End.of (A.dot k α h (standardDatum k C) j lam ▷
          A.E k α h (standardDatum k C) i (lam + α j) (lam + α j + α i) rfl) ^
            (-C.cartan j i).toNat := by
  rw [A_cross_comp_cross_of_symm (hQ := fun i j => (standardDatum_self_and_swap k C j i).2),
    show standardDatum k C i j =
      MvPolynomial.X 0 ^ (-C.cartan i j).toNat + MvPolynomial.X 1 ^ (-C.cartan j i).toNat by
    simp [standardDatum, hij, h0], sum_support_pow_add_pow]
  simp

/-- In `U` for a Cartan datum and the matrix `Q` of Khovanov and Lauda, the double crossing of
two strands of orthogonal colours `i ≠ j`, `a_ij = 0`, is the identity of `E_i E_j 1_λ`. -/
theorem U_cross_comp_cross_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (lam : X)
    [Fact (IsBubbleCompatible α h (standardDatum k C) c)] :
    U.cross k α h (standardDatum k C) c i j lam ≫
        (U.cross k α h (standardDatum k C) c j i lam ▷ eqToHom _) ≫
        eqToHom (show ((U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl) ≫ eqToHom _) ≫
              eqToHom _ =
          U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl from
              Subtype.ext (by simp)) =
      𝟙 _ := by
  rw [U_cross_comp_cross_of_symm k α h (standardDatum k C) c
      (hQ := fun i j => (standardDatum_self_and_swap k C j i).2),
    show standardDatum k C i j = 1 by simp [standardDatum, hij, h0],
    sum_support_one]
  simp [End.one_def]

/-- In `U` for a Cartan datum and the matrix `Q` of Khovanov and Lauda, the double crossing of
two strands of colours `i ≠ j` that are not orthogonal is the sum of `-a_ij` dots on the strand
`E_i` and `-a_ji` dots on the strand `E_j`. -/
theorem U_cross_comp_cross_of_cartan_ne_zero {i j : I} (hij : i ≠ j) (h0 : C.cartan i j ≠ 0)
    (lam : X)
    [Fact (IsBubbleCompatible α h (standardDatum k C) c)] :
    U.cross k α h (standardDatum k C) c i j lam ≫
        (U.cross k α h (standardDatum k C) c j i lam ▷ eqToHom _) ≫
        eqToHom (show ((U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl) ≫ eqToHom _) ≫
              eqToHom _ =
          U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ≫
            U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl from
              Subtype.ext (by simp)) =
      End.of (U.E k α h (standardDatum k C) c j lam (lam + α j) rfl ◁
          U.dot k α h (standardDatum k C) c i (lam + α j)) ^ (-C.cartan i j).toNat +
        End.of (U.dot k α h (standardDatum k C) c j lam ▷
          U.E k α h (standardDatum k C) c i (lam + α j) (lam + α j + α i) rfl) ^
            (-C.cartan j i).toNat := by
  rw [U_cross_comp_cross_of_symm k α h (standardDatum k C) c
      (hQ := fun i j => (standardDatum_self_and_swap k C j i).2),
    show standardDatum k C i j =
      MvPolynomial.X 0 ^ (-C.cartan i j).toNat + MvPolynomial.X 1 ^ (-C.cartan j i).toNat by
    simp [standardDatum, hij, h0], sum_support_pow_add_pow]
  simp

variable {α h}

/-- In `A` for a Cartan datum with `⟨h_i, α_j⟩ = a_ij`, the sideways crossing `σ_ii` at the
weight `μ = λ + α_i` is invertible when `⟨h_i, λ⟩ = -2`, that is `⟨h_i, μ⟩ = 0`: there
`E_i F_i 1_μ` and `F_i E_i 1_μ` are isomorphic, as the relation of `sl₂` demands. -/
theorem A_isIso_sideways_self_of_cartan (hα : ∀ i j, h i (α j) = C.cartan i j)
    (Q : I → I → MvPolynomial (Fin 2) k) (i : I) (lam : X) (hlam : h i lam = -2) :
    IsIso (A_sideways k α h Q i i lam) :=
  A_isIso_sideways_self k α h Q i lam (by rw [map_add, hα, C.cartan_diag, hlam]; rfl)

/-- In `A` for a Cartan datum with `⟨h_i, α_j⟩ = a_ij`, the counit `ε_{i,μ}` at the weight
`μ = λ + α_i` has a right inverse when `⟨h_i, λ⟩ > -2`, that is `⟨h_i, μ⟩ > 0`. -/
theorem A_exists_comp_counit_eq_id_of_cartan (hα : ∀ i j, h i (α j) = C.cartan i j)
    (Q : I → I → MvPolynomial (Fin 2) k) (i : I) (lam : X) (hlam : -2 < h i lam) :
    ∃ φ : 𝟙 (A.obj k α h Q (lam + α i)) ⟶
        A_EF k α h Q i lam,
      φ ≫ A.counit k α h Q i (lam + α i) = 𝟙 _ :=
  A_exists_comp_counit_eq_id k α h Q i lam (by rw [map_add, hα, C.cartan_diag]; omega)

/-- In `U` for a Cartan datum with `⟨h_i, α_j⟩ = a_ij`, the matrix `Q` of Khovanov and Lauda and
bubble parameters `1`, the clockwise bubble of colour `i` with `m = ⟨h_i, λ⟩ + 1` dots in the
region `μ = λ + α_i`, that is with `⟨h_i, μ⟩ - 1` dots, is the identity of `1_μ`. -/
theorem U_lunit_comp_dot_pow_comp_counit_of_cartan
    (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X) (m : ℕ)
    (hlam : (m : ℤ) = h i lam + 1)
    [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)] :
    U_lunitTo k α h (standardDatum k C) (fun _ _ => 1) i lam ≫
        U.F k α h (standardDatum k C) (fun _ _ => 1) i (lam + α i) lam
            (add_sub_cancel_right lam (α i)) ◁
          (End.of (U.dot k α h (standardDatum k C) (fun _ _ => 1) i lam) ^ m) ≫
        U_counitTo k α h (standardDatum k C) (fun _ _ => 1) i lam = 𝟙 _ := by
  have key := U_lunit_comp_dot_pow_comp_counit k α h (standardDatum k C) (fun _ _ => 1) i lam m
    (by rw [map_add, hα, C.cartan_diag]; omega)
  simpa using key

/-- In `U` for a Cartan datum with `⟨h_i, α_j⟩ = a_ij`, the matrix `Q` of Khovanov and Lauda and
bubble parameters `1`, the counterclockwise bubble of colour `i` with `m = 1 - ⟨h_i, μ⟩` dots in
the region `λ = μ - α_i`, that is with `-⟨h_i, λ⟩ - 1` dots, is the identity of `1_λ`. -/
theorem U_unit_comp_dot_pow_comp_lcounit_of_cartan
    (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X) (m : ℕ)
    (hmu : (m : ℤ) = 1 - h i (lam + α i))
    [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)] :
    U.unit k α h (standardDatum k C) (fun _ _ => 1) i lam ≫
        (End.of (U.dot k α h (standardDatum k C) (fun _ _ => 1) i lam) ^ m) ▷
          U.F k α h (standardDatum k C) (fun _ _ => 1) i (lam + α i) lam
            (add_sub_cancel_right lam (α i)) ≫
        U.lcounit k α h (standardDatum k C) (fun _ _ => 1) i lam = 𝟙 _ := by
  have key := U_unit_comp_dot_pow_comp_lcounit k α h (standardDatum k C) (fun _ _ => 1) i lam m
    (by rw [map_add, hα, C.cartan_diag] at hmu; omega)
  simpa using key

end Cartan

section RankOne

open RankOne

/-- For `sl₂` (one index, weights `ℤ`, simple root `2`) the bubble parameters are compatible with
`Q`, whatever `Q` is, exactly when they are constant along the root lattice:
`c (μ + 2) = c μ`. So parameters with `c 2 ≠ c 0` are not compatible. -/
theorem isBubbleCompatible_rankOne_iff (k : Type) [CommRing k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (c : ℤ → Unit → kˣ) :
    IsBubbleCompatible root coroot Q c ↔ ∀ mu : ℤ, c (mu + 2) () = c mu () :=
  ⟨fun hc mu => hc.1 mu (),
    fun hc => ⟨fun mu _ => hc mu, fun _ i j hij => absurd (Subsingleton.elim i j) hij⟩⟩

/-- For `sl₂` the parameters that are `1` at the weight `0` and `-1` at every other weight are
not compatible with any `Q`: they differ at `0` and at `0 + 2`. -/
theorem not_isBubbleCompatible_rankOne (Q : Unit → Unit → MvPolynomial (Fin 2) ℚ) :
    ¬IsBubbleCompatible root coroot Q (fun mu _ => if mu = 0 then 1 else -1) := fun hc => by
  have h2 := congrArg Units.val ((isBubbleCompatible_rankOne_iff ℚ Q _).1 hc 0)
  norm_num at h2

/-- **The two-dimensional representation of `sl₂` as a model of `U`.** For `sl₂` (one index,
weights `ℤ`, simple root `2`, simple coroot the identity), any `Q`, a constant bubble parameter
`c₀` and any scalar `ξ`, there are linear forms on the 2-morphisms of `U` that are
multiplicative for vertical composition and send the identity of `E 1_{-1}` to `1`, the dot on
`E 1_{-1}` to `ξ`, the unit and the counit of the first duality to `1`, and the unit and the
counit of the second duality to `c₀` and to its inverse. In particular none of these generators
is zero, and the dot is not a scalar. -/
theorem U_exists_multiplicative (k : Type) [CommRing k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (c₀ : kˣ) (ξ : k) :
    ∃ ev : ∀ {a b : U k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q fun _ _ => c₀}
        {f g : a ⟶ b}, (f ⟶ g) →ₗ[k] k,
      (∀ {a b : U k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q fun _ _ => c₀} {f g h : a ⟶ b}
        (η : f ⟶ g) (θ : g ⟶ h), ev (η ≫ θ) = ev η * ev θ) ∧
      ev (𝟙 (U.E k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀) () (-1) (-1 + 2)
          rfl)) = 1 ∧
      ev (U.dot k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀) () (-1)) = ξ ∧
      ev (U.unit k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀) () (-1)) = 1 ∧
      ev (U.counit k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀) () 1) = 1 ∧
      ev (U.lunit k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀) () 1) = c₀ ∧
      ev (U.lcounit k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q (fun _ _ => c₀) () (-1)) =
        ((c₀⁻¹ : kˣ) : k) :=
  ⟨fun {_ _ f g} => characterU Q c₀ ξ f g, fun η θ => characterU_comp Q c₀ ξ η θ,
    characterU_id_E Q c₀ ξ, characterU_dot Q c₀ ξ, characterU_unit Q c₀ ξ,
    characterU_counit Q c₀ ξ, characterU_lunit Q c₀ ξ, characterU_lcounit Q c₀ ξ⟩

/-- **The two-dimensional representation of `sl₂` as a model of `A`.** For `sl₂`, any `Q` and
any scalar `ξ`, there are linear forms on the 2-morphisms of `A` that are multiplicative for
vertical composition and send the identity of `E 1_{-1}` to `1`, the dot on `E 1_{-1}` to `ξ`,
and the unit and the counit of the duality to `1`. -/
theorem A_exists_multiplicative (k : Type) [CommRing k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k) :
    ∃ ev : ∀ {a b : A k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q} {f g : a ⟶ b},
        (f ⟶ g) →ₗ[k] k,
      (∀ {a b : A k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q} {f g h : a ⟶ b}
        (η : f ⟶ g) (θ : g ⟶ h), ev (η ≫ θ) = ev η * ev θ) ∧
      ev (𝟙 (A.E k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q () (-1) (-1 + 2) rfl)) = 1 ∧
      ev (A.dot k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q () (-1)) = ξ ∧
      ev (A.unit k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q () (-1)) = 1 ∧
      ev (A.counit k (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) Q () 1) = 1 :=
  ⟨fun {_ _ f g} => characterA Q ξ f g, fun η θ => characterA_comp Q ξ η θ,
    characterA_id_E Q ξ, characterA_dot Q ξ, characterA_unit Q ξ, characterA_counit Q ξ⟩

/-- In `U` for `sl₂` over the rational numbers, the dot on `E 1_{-1}` is not a scalar multiple
of the identity. -/
theorem U_dot_ne_smul_id (r : ℚ) :
    U.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1) () (-1) ≠ r • 𝟙 _ := by
  obtain ⟨ev, -, hE, hdot, -⟩ := U_exists_multiplicative ℚ (fun _ _ => 0) 1 (r + 1)
  intro h
  have h1 := congrArg ev h
  rw [hdot, map_smul, hE] at h1
  simp at h1

/-- In `A` for `sl₂` over the rational numbers, the dot on `E 1_{-1}` is not a scalar multiple
of the identity. -/
theorem A_dot_ne_smul_id (r : ℚ) :
    A.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1) ≠
      r • 𝟙 _ := by
  obtain ⟨ev, -, hE, hdot, -⟩ := A_exists_multiplicative ℚ (fun _ _ => 0) (r + 1)
  intro h
  have h1 := congrArg ev h
  rw [hdot, map_smul, hE] at h1
  simp at h1

/-- In `A` for `sl₂` over the rational numbers, the identity of `E 1_{-1}` is not zero. -/
theorem A_id_ne_zero :
    𝟙 (A.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1) (-1 + (2
        : ℤ)) rfl) ≠
      0 := by
  obtain ⟨ev, -, hE, -⟩ := A_exists_multiplicative ℚ (fun _ _ => 0) 0
  intro h
  have h1 := congrArg ev h
  rw [hE, map_zero] at h1
  exact one_ne_zero h1

/-- In `A` for `sl₂` over the rational numbers, no power of the dot on `E 1_{-1}` is zero: the
dot is not nilpotent. -/
theorem A_dot_pow_ne_zero (n : ℕ) :
    End.asHom (End.of (A.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0) () (-1)) ^ n) ≠ 0 := by
  obtain ⟨ev, hmul, hE, hdot, -⟩ := A_exists_multiplicative ℚ (fun _ _ => 0) 1
  have key : ev (End.asHom (End.of (A.dot ℚ (fun _ : Unit => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1)) ^ n)) = 1 := by
    induction n with
    | zero => exact hE
    | succ n ih =>
      rw [pow_succ']
      exact (hmul _ _).trans (by rw [ih, one_mul]; exact hdot)
  intro h
  rw [h, map_zero] at key
  exact zero_ne_one key

/-- In `A` for `sl₂` over the rational numbers `F 1_1` is not a zero 1-morphism: the two-dimensional
representation sends the unit ending at `F E 1_{-1}` to `1`. -/
theorem A_id_F_ne_zero :
    𝟙 (A.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1 + 2)
      (-1) (add_sub_cancel_right _ _)) ≠ 0 := by
  obtain ⟨ev, -, -, -, hu, -⟩ := A_exists_multiplicative ℚ (fun _ _ => 0) 0
  intro h0
  have hz : 𝟙 (A.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1)
      (-1 + (2 : ℤ)) rfl ≫ A.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0) () (-1 + 2) (-1) (add_sub_cancel_right _ _)) = 0 := by
    rw [← Bicategory.whiskerLeft_id, h0]
    simpa using (A ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0)).str.2.2.2.2.1 (A.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (fun _ _ => 0) () (-1) (-1 + (2 : ℤ)) rfl) (1 : ℚ) 0 0
  have h1 : A.unit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) ()
      (-1) = 0 := by
    rw [← Category.comp_id (A.unit _ _ _ _ _ _), hz]
    exact Limits.comp_zero
  rw [h1, map_zero] at hu
  exact zero_ne_one hu

/-- In `U` for `sl₂` over the rational numbers, with bubble parameters `1`, the cap `ε'` from
`F E 1_{-1}` to the identity `1_{-1}` is not zero. -/
theorem U_lcounit_ne_zero :
    U.lcounit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1) () (-1) ≠ 0 := by
  obtain ⟨ev, -, -, -, -, -, -, hlcounit⟩ := U_exists_multiplicative ℚ (fun _ _ => 0) 1 0
  intro h
  have h1 := congrArg ev h
  rw [hlcounit, map_zero] at h1
  simp at h1

/-- The two-dimensional representation of `sl₂` gives a model of `U` on diagrams: there are
linear forms on the 2-morphisms of `U` that send the class of every span of diagrams `m` between
words supported on the weights `-1` and `1` to its scalar `charHom … m`, obtained by replacing
each generator by its scalar (a dot by `ξ`, a crossing by `0`, the units and counits by `1`, `1`,
`c₀` and `c₀⁻¹`). Since the class of a relation is zero, every relation between supported words
has scalar zero. -/
theorem U_exists_character (k : Type) [CommRing k] (c₀ : kˣ) (ξ : k) :
    ∃ ev : ∀ {a b : U k root coroot (fun _ _ => 0) (fun _ _ => c₀)} (f g : a ⟶ b),
        (f ⟶ g) →ₗ[k] k,
      ∀ {a b : U k root coroot (fun _ _ => 0) (fun _ _ => c₀)} (f g : a ⟶ b)
        (m : PreCell k (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ)))
        (hm : m ∈ cells k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          a.as f.1 g.1),
        Supported (act root) support a.as f.1 → Supported (act root) support a.as g.1 →
          ev f g (cell f g m hm) =
            charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support
              (val ξ (valLeft c₀)) a.as m :=
  ⟨fun f g => character (charHom_U (fun _ _ => 0) c₀ ξ) f g,
    fun _ _ _ hm hf hg => character_cell _ hf hg hm⟩

/-- The two-dimensional representation of `sl₂` gives a model of `A` on diagrams: there are
linear forms on the 2-morphisms of `A` that send the class of every span of diagrams `m` between
words supported on the weights `-1` and `1` to its scalar `charHom … m`, obtained by replacing
each generator by its scalar (a dot by `ξ`, a crossing and the inverse `ψ` of the sideways
crossing by `0`, the unit, the counit and the entries `φ`, `χ` of the inverses by `1`). Since
the class of a relation is zero, every relation between supported words has scalar zero. -/
theorem A_exists_character (k : Type) [CommRing k] (ξ : k) :
    ∃ ev : ∀ {a b : A k root coroot (fun _ _ => 0)} (f g : a ⟶ b), (f ⟶ g) →ₗ[k] k,
      ∀ {a b : A k root coroot (fun _ _ => 0)} (f g : a ⟶ b)
        (m : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot)))
        (hm : m ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
          (Gen.cod (invCod coroot)) a.as f.1 g.1),
        Supported (act root) support a.as f.1 → Supported (act root) support a.as g.1 →
          ev f g (cell f g m hm) =
            charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
              (val ξ valInv) a.as m :=
  ⟨fun f g => character (charHom_A (fun _ _ => 0) ξ) f g,
    fun _ _ _ hm hf hg => character_cell _ hf hg hm⟩

/-- In `U` for `sl₂` over the rational numbers, with bubble parameters `1`, no clockwise bubble
with dots in the region `1` is zero: there `⟨h, 1⟩ - 1 = 0`, so that every number `m` of dots is
allowed, and the two-dimensional representation sends the bubble with `m` dots to `1` when it
sends the dot to `1`. -/
theorem U_lunit_comp_dot_pow_comp_counit_ne_zero (m : ℕ) :
    U_lunitTo ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) () (-1) ≫
      U.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          (fun _ _ => 1) () (-1 + 2) (-1) rfl ◁
        (End.of (U.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          (fun _ _ => 1) () (-1)) ^ m) ≫
      U_counitTo ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) () (-1) ≠ 0 := by
  have hF : characterU (k := ℚ) (fun _ _ => 0) 1 1 _ _
      (U.F ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1 + 2) (-1) rfl ◁
        U.dot ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)) = 1 :=
    (character_whiskerLeft (charHom_U (fun _ _ => 0) 1 1) _ _ supported_EF supported_EF).trans
      (characterU_dot (fun _ _ => 0) 1 1)
  have hpow : characterU (k := ℚ) (fun _ _ => 0) 1 1 _ _
      (End.asHom (End.of (U.F ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1 + 2) (-1) rfl ◁
        U.dot ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)) ^ m)) = 1 := by
    induction m with
    | zero => exact character_id (charHom_U (fun _ _ => 0) 1 1) supported_EF
    | succ m ih =>
      rw [pow_succ']
      exact (characterU_comp _ _ _ _ _).trans (by rw [ih, one_mul]; exact hF)
  intro h0
  rw [whiskerLeft_pow] at h0
  have h1 : characterU (k := ℚ) (fun _ _ => 0) 1 1 _ _
      (U_lunitTo ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) ≫
        End.asHom (End.of (U.F ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1 + 2) (-1) rfl ◁
          U.dot ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)) ^ m) ≫
        U_counitTo ℚ root coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)) = 0 :=
    (congrArg _ h0).trans (map_zero _)
  rw [characterU_comp, characterU_comp] at h1
  have h5 := congrArg₂ (· * ·) (characterU_lunit (k := ℚ) (fun _ _ => 0) 1 1)
    (congrArg₂ (· * ·) hpow (characterU_counit (k := ℚ) (fun _ _ => 0) 1 1))
  have h6 : ((1 : ℚˣ) : ℚ) * (1 * 1) = 0 := h5.symm.trans h1
  norm_num at h6

end RankOne

section Torsion

open Polynomial in
/-- **No 1-morphism of `A` for `sl₂` is zero.** For `sl₂` (one index, weights `ℤ`, simple root `2`,
simple coroot the identity) over an integral domain and with `Q = 0`, no non-zero scalar kills the
identity 2-morphism of a 1-morphism of `A`, at any weight. -/
theorem A_sl2_smul_id_ne_zero (k : Type) [CommRing k] [IsDomain k]
    (a b : A k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)) (f : a ⟶ b)
    (r : k) (hr : r ≠ 0) : r • 𝟙 f ≠ 0 := by
  have : Infinite (FractionRing k[X]) := .of_injective _ (IsFractionRing.injective k[X] _)
  have key : ∀ {a b : PresentedBicategory k (act FixedPoint.root)
      (Gen.reg (invReg FixedPoint.coroot)) (Gen.dom (invDom FixedPoint.coroot))
      (Gen.cod (invCod FixedPoint.coroot)) (fun lam x y =>
        coreRel k FixedPoint.root (fun _ _ => 0) lam x y ∪
          invRel k FixedPoint.root FixedPoint.coroot lam x y)} (f : a ⟶ b), r • 𝟙 f ≠ 0 := by
    intro a b f h0
    rw [id_eq_cell, ← cell_smul, cell_eq_zero_iff] at h0
    exact FixedPoint.smul_one_notMem_rel k (FractionRing k[X]) a.as f.1 (by simpa using hr) h0
  exact key f

/-- **The identity 2-morphisms of `U` for `sl₂` over the integers are not torsion.** For `sl₂`
(one index, weights `ℤ`, simple root `2`, simple coroot the identity), `Q = 0` and bubble
parameters `1`, no non-zero integer multiple of the identity 2-morphism of a 1-morphism of `U`
vanishes. -/
theorem U_sl2_zsmul_id_ne_zero
    (a b : U ℤ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1)) (f : a ⟶ b) (m : ℤ) (hm : m ≠ 0) : m • 𝟙 f ≠ 0 :=
  U.sl2_zsmul_id_ne_zero a b f m hm

/-- In `U` for `sl₂` over the integers, with bubble parameters `1`, the crossing `τ` of
`E E 1_λ` is not zero, for every weight `λ`. -/
theorem U_sl2_cross_ne_zero (lam : ℤ) :
    U.cross ℤ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1) 0 0 lam ≠ 0 := by
  intro h0
  have h1 := U_dot_comp_cross_self ℤ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) (fun _ _ => 1) 0 lam
  rw [h0, Limits.comp_zero, Limits.zero_comp, sub_zero] at h1
  exact U_sl2_zsmul_id_ne_zero _ _ _ 1 one_ne_zero
    ((one_smul _ _).trans (h1.symm.trans Limits.zero_comp))

end Torsion

section TwoColour

open TwoColour

/-- **The tensor product of two-dimensional representations as a model of `U`.** For
`sl₂ × sl₂` (indices `false`, `true`, weights `ℤ × ℤ`, simple roots `(2, 0)` and `(0, 2)`, simple
coroots the coordinates), `Q i j = t` for `i ≠ j` and `Q i i = 0`, scalars `s i j` with
`s false true * s true false = t`, and bubble parameters with `c (μ + α_j) i = t * c μ i` for
`i ≠ j` and `c (μ + α_i) i = c μ i`, there are linear forms on the 2-morphisms of `U` that send
the class of every span of diagrams `m` between words supported on the four weights `(±1, ±1)`
to its scalar `charHom … m`, obtained by replacing each generator by its scalar: a dot of colour
`i` by `ξ i`, a crossing `τ_ij` by `s i j`, the unit and counit of the first duality by `1`, and
the unit and counit of colour `i` of the second duality in the region `μ` by `c μ i` and its
inverse. Since the class of a relation is zero, every relation between supported words has
scalar zero; this includes the cyclicity of the crossings and the mixed relations. -/
theorem U_exists_character_twoColour (k : Type) [Field k] (ξ : Bool → k) (s : Bool → Bool → k)
    (t : k) (hs : s false true * s true false = t) (c : ℤ × ℤ → Bool → kˣ)
    (hc : ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i)
    [Fact (IsBubbleCompatible root coroot (Q t) c)] :
    ∃ ev : ∀ {a b : U k root coroot (Q t) c} (f g : a ⟶ b), (f ⟶ g) →ₗ[k] k,
      ∀ {a b : U k root coroot (Q t) c} (f g : a ⟶ b)
        (m : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (LeftGen Bool (ℤ × ℤ))))
        (hm : m ∈ cells k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          a.as f.1 g.1),
        Supported (act root) support a.as f.1 → Supported (act root) support a.as g.1 →
          ev f g (cell f g m hm) =
            charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support
              (val ξ s (valLeft c)) a.as m :=
  ⟨fun f g => character (charHom_U ξ s t hs c hc) f g,
    fun _ _ _ hm hf hg => character_cell _ hf hg hm⟩

/-- **The tensor product of two-dimensional representations as a model of `A`.** For
`sl₂ × sl₂`, `Q i j = t ≠ 0` for `i ≠ j` and `Q i i = 0`, and scalars `s i j` with
`s false true * s true false = t`, there are linear forms on the 2-morphisms of `A` that send
the class of every span of diagrams `m` between words supported on the four weights `(±1, ±1)`
to its scalar `charHom … m`, obtained by replacing each generator by its scalar: a dot of colour
`i` by `ξ i`, a crossing `τ_ij` by `s i j`, the inverse `ψ_ij` of the sideways crossing `σ_ij` by
the inverse of `s j i` for `i ≠ j` and by `0` for `i = j`, and the unit, the counit and the
entries `φ`, `χ` of the inverses by `1`. -/
theorem A_exists_character_twoColour (k : Type) [Field k] (ξ : Bool → k) (s : Bool → Bool → k)
    (t : k) (ht : t ≠ 0) (hs : s false true * s true false = t) :
    ∃ ev : ∀ {a b : A k root coroot (Q t)} (f g : a ⟶ b), (f ⟶ g) →ₗ[k] k,
      ∀ {a b : A k root coroot (Q t)} (f g : a ⟶ b)
        (m : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (InvGen coroot)))
        (hm : m ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
          (Gen.cod (invCod coroot)) a.as f.1 g.1),
        Supported (act root) support a.as f.1 → Supported (act root) support a.as g.1 →
          ev f g (cell f g m hm) =
            charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
              (val ξ s (valInv s)) a.as m :=
  ⟨fun f g => character (charHom_A ξ s t ht hs) f g,
    fun _ _ _ hm hf hg => character_cell _ hf hg hm⟩

/-- In the model of `U` given by the tensor product of two-dimensional representations, the
linear forms are multiplicative for vertical composition and send the crossings `τ_ij` of two
strands of different colours at the weight `(-1, -1)` to the scalars `s i j`. -/
theorem U_exists_multiplicative_twoColour (k : Type) [Field k] (ξ : Bool → k)
    (s : Bool → Bool → k) (t : k) (hs : s false true * s true false = t)
    (c : ℤ × ℤ → Bool → kˣ)
    (hc : ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i)
    [Fact (IsBubbleCompatible root coroot (Q t) c)] :
    ∃ ev : ∀ {a b : U k root coroot (Q t) c} {f g : a ⟶ b}, (f ⟶ g) →ₗ[k] k,
      (∀ {a b : U k root coroot (Q t) c} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
        ev (η ≫ θ) = ev η * ev θ) ∧
      ev (U.cross k root coroot (Q t) c false true (-1, -1)) = s false true ∧
      ev (U.cross k root coroot (Q t) c true false (-1, -1)) = s true false :=
  ⟨fun {_ _ f g} => characterU ξ s t hs c hc f g, fun η θ => characterU_comp ξ s t hs c hc η θ,
    characterU_cross ξ s t hs c hc false true (by decide),
    characterU_cross ξ s t hs c hc true false (by decide)⟩

/-- In the model of `A` given by the tensor product of two-dimensional representations, the
linear forms are multiplicative for vertical composition and send the crossings `τ_ij` of two
strands of different colours at the weight `(-1, -1)` to the scalars `s i j`. -/
theorem A_exists_multiplicative_twoColour (k : Type) [Field k] (ξ : Bool → k)
    (s : Bool → Bool → k) (t : k) (ht : t ≠ 0) (hs : s false true * s true false = t) :
    ∃ ev : ∀ {a b : A k root coroot (Q t)} {f g : a ⟶ b}, (f ⟶ g) →ₗ[k] k,
      (∀ {a b : A k root coroot (Q t)} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
        ev (η ≫ θ) = ev η * ev θ) ∧
      ev (A.cross k root coroot (Q t) false true (-1, -1)) = s false true ∧
      ev (A.cross k root coroot (Q t) true false (-1, -1)) = s true false :=
  ⟨fun {_ _ f g} => characterA ξ s t ht hs f g, fun η θ => characterA_comp ξ s t ht hs η θ,
    characterA_cross ξ s t ht hs false true (by decide),
    characterA_cross ξ s t ht hs true false (by decide)⟩

/-- For `sl₂ × sl₂` with `Q i j = t` for `i ≠ j`, the bubble parameters are compatible with `Q`
exactly when `c (μ + α_i) i = c μ i` and `c (μ + α_j) i = t * c μ i` for `i ≠ j`: here
`⟨h_i, α_j⟩ = 0`, and `t_ij` is the constant coefficient `t` of `Q i j`. -/
theorem isBubbleCompatible_twoColour_iff (k : Type) [Field k] (t : k) (c : ℤ × ℤ → Bool → kˣ) :
    IsBubbleCompatible root coroot (Q t) c ↔
      ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i := by
  refine ⟨fun hc lam i j => ?_, fun hc => isBubbleCompatible hc⟩
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, one_mul, hc.1 lam i]
  · rw [if_neg hij, hc.2 lam i j hij]
    congr 1
    revert hij
    cases i <;> cases j <;> simp [Q, coroot, root]

/-- For `sl₂ × sl₂` over the rational numbers with `Q i j = 2` for `i ≠ j`, the bubble
parameters `1` are not compatible: the scalar `t = 2` is part of the condition. -/
theorem not_isBubbleCompatible_twoColour_one :
    ¬IsBubbleCompatible root coroot (Q (2 : ℚ)) (fun _ _ => 1) := fun hc => by
  simpa using (isBubbleCompatible_twoColour_iff ℚ 2 _).1 hc 0 false true

/-- For `sl₂ × sl₂` and every invertible scalar `t` there are bubble parameters compatible with
`t`: `c μ i` is the power of `t` whose exponent is half the coordinate of `μ` of the other colour,
rounded down. -/
theorem exists_compatible_twoColour (k : Type) [Field k] (t : kˣ) :
    ∃ c : ℤ × ℤ → Bool → kˣ,
      ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else (t : k)) * c lam i := by
  refine ⟨fun lam i => t ^ ((if i then lam.1 else lam.2) / 2), fun lam i j => ?_⟩
  have h2 : ∀ x : ℤ, (x + 2) / 2 = x / 2 + 1 := fun x =>
    (Int.add_ediv_of_dvd_right (dvd_refl 2)).trans (by norm_num)
  cases i <;> cases j <;> simp [root, h2, zpow_add, mul_comm]

/-- In `U` for `sl₂ × sl₂` over a field, with `Q i j = t` for `i ≠ j` and bubble parameters
compatible with `t`, the crossing of a strand of colour `false` with a strand of colour `true`
at the weight `(-1, -1)` is not zero. -/
theorem U_cross_ne_zero (k : Type) [Field k] (t : k) (c : ℤ × ℤ → Bool → kˣ)
    (hc : ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i)
    [Fact (IsBubbleCompatible root coroot (Q t) c)] :
    U.cross k root coroot (Q t) c false true (-1, -1) ≠ 0 := by
  obtain ⟨ev, -, h1, -⟩ := U_exists_multiplicative_twoColour k (fun _ => 0)
    (fun i _ => if i then 1 else t) t (mul_one t) c hc
  intro h
  have h2 := congrArg ev h
  rw [h1, map_zero] at h2
  exact t_ne_zero hc h2

/-- In `A` for `sl₂ × sl₂` over a field, with `Q i j = t ≠ 0` for `i ≠ j`, the crossing of a
strand of colour `false` with a strand of colour `true` at the weight `(-1, -1)` is not zero. -/
theorem A_cross_ne_zero (k : Type) [Field k] (t : k) (ht : t ≠ 0) :
    A.cross k root coroot (Q t) false true (-1, -1) ≠ 0 := by
  obtain ⟨ev, -, h1, -⟩ := A_exists_multiplicative_twoColour k (fun _ => 0)
    (fun i _ => if i then 1 else t) t ht (mul_one t)
  intro h
  have h2 := congrArg ev h
  rw [h1, map_zero] at h2
  exact ht h2

end TwoColour

section StandardRep

open StandardRep

/-- The standard representation of `sl₃` is a model of `A` (existence of the linear forms): for
the simple roots `(2, -1)` and `(-1, 2)`, the coordinates of `ℤ × ℤ` as simple coroots, the
matrix `Q` with `Q_{false,true}(u, v) = a u + b v` and `Q_{true,false}(u, v) = b u + a v`, and
scalars with `b * ξ true + a * ξ false = 0`, there are linear forms on the 2-morphisms of `A`
that send the class of every span of diagrams `m` between words supported on the three weights
`(1, 0)`, `(-1, 1)`, `(0, -1)` to its scalar `charHom … m`, obtained by replacing each generator
by its scalar: a dot of colour `i` by `ξ i`, the crossings and the inverses `ψ_ij` of the
sideways crossings by `0`, and the unit, the counit and the entries `φ`, `χ` of the inverses by
`1`. -/
theorem A_exists_character_standardRep (k : Type) [CommRing k] (a b : k) (ξ : Bool → k)
    (hξ : b * ξ true + a * ξ false = 0) :
    ∃ ev : ∀ {x y : A k root coroot (Q a b)} (f g : x ⟶ y), (f ⟶ g) →ₗ[k] k,
      ∀ {x y : A k root coroot (Q a b)} (f g : x ⟶ y)
        (m : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (InvGen coroot)))
        (hm : m ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
          (Gen.cod (invCod coroot)) x.as f.1 g.1),
        Supported (act root) support x.as f.1 → Supported (act root) support x.as g.1 →
          ev f g (cell f g m hm) =
            charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
              (val ξ valInv) x.as m :=
  ⟨fun f g => character (charHom_A a b ξ hξ) f g,
    fun _ _ _ hm hf hg => character_cell _ hf hg hm⟩

/-- The 1-morphism `E_true 1_{(0, -1)}` of `A` for `sl₃`. -/
noncomputable abbrev A_lower (k : Type) [CommRing k] (a b : k) :=
  A.E k root coroot (Q a b) true (0, -1) ((0, -1) + root true) rfl

/-- The 1-morphism `E_false` of `A` for `sl₃` at the weight where `E_true 1_{(0, -1)}` ends. -/
noncomputable abbrev A_upper (k : Type) [CommRing k] (a b : k) :=
  A.E k root coroot (Q a b) false ((0, -1) + root true) ((0, -1) + root true + root false) rfl

/-- In the model of `A` given by the standard representation of `sl₃`, the linear forms are
multiplicative for vertical composition; on `E_false E_true 1_{(0, -1)}` they send the identity
to `1`, the dot on the strand `E_true` to `ξ true` and the dot on the strand `E_false` to
`ξ false`, and they send the crossing `τ_{false,true}` that starts there to `0`. With the
quadratic relation `τ_ij ; τ_ji = Q_ji(x_j, x_i)` this is why `Q_{true,false}(ξ true, ξ false)`
has to vanish. -/
theorem A_exists_multiplicative_standardRep (k : Type) [CommRing k] (a b : k) (ξ : Bool → k)
    (hξ : b * ξ true + a * ξ false = 0) :
    ∃ ev : ∀ {x y : A k root coroot (Q a b)} {f g : x ⟶ y}, (f ⟶ g) →ₗ[k] k,
      (∀ {x y : A k root coroot (Q a b)} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h),
        ev (η ≫ θ) = ev η * ev θ) ∧
      ev (𝟙 (A_lower k a b ≫ A_upper k a b)) = 1 ∧
      ev (A.dot k root coroot (Q a b) true (0, -1) ▷ A_upper k a b) = ξ true ∧
      ev (A_lower k a b ◁ A.dot k root coroot (Q a b) false ((0, -1) + root true)) = ξ false ∧
      ev (A.cross k root coroot (Q a b) false true (0, -1)) = 0 :=
  ⟨fun {_ _ f g} => characterA a b ξ hξ f g, fun η θ => characterA_comp a b ξ hξ η θ,
    characterA_id_EE a b ξ hξ, characterA_dot_whiskerRight a b ξ hξ,
    characterA_whiskerLeft_dot a b ξ hξ, characterA_cross a b ξ hξ⟩

/-- For `sl₃` with `Q_{false,true}(u, v) = a u + b v` and `Q_{true,false}(u, v) = b u + a v`,
the bubble parameters are compatible with `Q` exactly when `c (μ + α_i) i = c μ i`,
`c (μ + α_true) false = a * c μ false` and `c (μ + α_false) true = b * c μ true`: the scalar
`t_ij` is the coefficient of the first variable in `Q i j`. -/
theorem isBubbleCompatible_standardRep_iff (k : Type) [CommRing k] (a b : k)
    (c : ℤ × ℤ → Bool → kˣ) :
    IsBubbleCompatible root coroot (Q a b) c ↔
      ∀ lam i j,
        (c (lam + root j) i : k) = (if i = j then 1 else if j then a else b) * c lam i := by
  have h01 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    simpa using DFunLike.congr_fun h 0
  have hQ : ∀ i j, i ≠ j →
      (Q a b i j).coeff (Finsupp.single 0 (-coroot i (root j)).toNat) =
        if j then a else b := fun i j hij => by
    cases i <;> cases j <;> first | exact absurd rfl hij | skip
    · simp [Q, coroot, root, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01]
    · simp [Q, coroot, root, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01]
  refine ⟨fun hc lam i j => ?_, fun hc => ⟨fun mu i => Units.ext ?_, fun mu i j hij => ?_⟩⟩
  · by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, one_mul, hc.1 lam i]
    · rw [if_neg hij, hc.2 lam i j hij, hQ i j hij]
  · rw [hc mu i i, if_pos rfl, one_mul]
  · rw [hQ i j hij, hc mu i j, if_neg hij]

/-- For `sl₃` and all units `a`, `b` there are bubble parameters compatible with `Q`: powers of
`a` and of `b` with the exponents `(x + 2 y) / 3` and `(2 x + y) / 3`, rounded down, at the weight
`(x, y)`. -/
theorem exists_compatible_standardRep (k : Type) [CommRing k] (a b : kˣ) :
    ∃ c : ℤ × ℤ → Bool → kˣ, IsBubbleCompatible root coroot (Q (a : k) b) c := by
  refine ⟨fun lam i =>
    if i then b ^ ((2 * lam.1 + lam.2) / 3) else a ^ ((lam.1 + 2 * lam.2) / 3),
    (isBubbleCompatible_standardRep_iff k _ _ _).2 fun lam i j => ?_⟩
  obtain ⟨x, y⟩ := lam
  have h1 : (x + 2 + 2 * (y + -1)) / 3 = (x + 2 * y) / 3 := by congr 1; ring
  have h2 : (x + -1 + 2 * (y + 2)) / 3 = (x + 2 * y) / 3 + 1 := by omega
  have h3 : (2 * (x + 2) + (y + -1)) / 3 = (2 * x + y) / 3 + 1 := by omega
  have h4 : (2 * (x + -1) + (y + 2)) / 3 = (2 * x + y) / 3 := by congr 1; ring
  cases i <;> cases j <;> simp [root, h1, h2, h3, h4, zpow_add] <;> ring

/-- For `sl₃` over the rational numbers with `Q_{false,true}(u, v) = 2 u + v`, the bubble
parameters `1` are not compatible. -/
theorem not_isBubbleCompatible_standardRep_one :
    ¬IsBubbleCompatible root coroot (Q (2 : ℚ) 1) (fun _ _ => 1) := fun hc => by
  simpa using (isBubbleCompatible_standardRep_iff ℚ 2 1 _).1 hc 0 false true

/-- **The standard representation of `sl₃` and the law of the bubble parameters.** For `sl₃`
with `Q_{false,true}(u, v) = a u + b v` and `Q_{true,false}(u, v) = b u + a v`, whose leading
coefficients are `t_{false,true} = a` and `t_{true,false} = b`, both non-zero, and bubble
parameters with `c (λ + α_j) i = t_ij c λ i` for `i ≠ j` and `c (λ + α_i) i = c λ i`, the
1-morphisms `E_false 1_{(-1, 1)}` and `E_true 1_{(0, -1)}` of `U` are not zero: their identity
2-morphisms are not zero. -/
theorem U_id_E_ne_zero_standardRep (k : Type) [Field k] (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (c : ℤ × ℤ → Bool → kˣ)
    (hc : ∀ lam i j,
      (c (lam + root j) i : k) = (if i = j then 1 else if j then a else b) * c lam i)
    [Fact (IsBubbleCompatible root coroot (Q a b) c)] :
    𝟙 (U.E k root coroot (Q a b) c false (-1, 1) ((-1, 1) + root false) rfl) ≠ 0 ∧
      𝟙 (U.E k root coroot (Q a b) c true (0, -1) ((0, -1) + root true) rfl) ≠ 0 :=
  have hc' : ∀ lam i j, c (lam + root j) i =
      (if i = j then 1 else if j then Units.mk0 a ha else Units.mk0 b hb) * c lam i :=
    fun lam i j => Units.ext (by rw [hc]; split_ifs <;> simp)
  haveI : Fact (IsBubbleCompatible root coroot
      (Q (Units.mk0 a ha : k) (Units.mk0 b hb : k)) c) := ‹Fact (IsBubbleCompatible _ _ _ c)›
  ⟨U_id_E_false_ne_zero (Units.mk0 a ha) (Units.mk0 b hb) c hc',
    U_id_E_true_ne_zero (Units.mk0 a ha) (Units.mk0 b hb) c hc'⟩

end StandardRep

section CoreHalf

/-- The common relations on three strands are relations of Rouquier's category `B` of quiver
Hecke algebras. For a matrix `Q` with `Q_ss = 0` there is an algebra map from the diagrams of the
2-categories to the diagrams of `B` that sends a dot, and a crossing, standing between words of
`E`'s to the dot, and the crossing, of `B` between the words of their colours, and under which
every common relation that starts at `E_i E_j E_l 1_λ` lies in the ideal of the relations of `B`
from `E_i E_j E_l`. So the two ways of crossing three strands `E_i E_j E_i` differ in both by the
same divided difference of `Q`, with the same sign. -/
theorem coreRel_three_strands_mem_ideal_half (k : Type) [CommRing k] (I : Type) (X : Type)
    [AddCommGroup X] (Ex : Type) (α : I → X) (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ : ∀ s, Q s s = 0) :
    ∃ φ : PreCell k (Letter I) (Gen I X Ex) →ₐ[k] PreCell k I (HalfGen I),
      (∀ (lam : X) (u : List I) (s : I) (v : List I),
        φ (gen k α lam (u.map (Prod.mk 1)) (Gen.dot s) (v.map (Prod.mk 1))) =
          halfDot k u s v) ∧
      (∀ (lam : X) (u : List I) (s t : I) (v : List I),
        φ (gen k α lam (u.map (Prod.mk 1)) (Gen.cross s t) (v.map (Prod.mk 1))) =
          halfCross k u s t v) ∧
      ∀ (lam : X) (i j l : I) (y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X Ex)),
        ρ ∈ coreRel k α Q lam [(1, i), (1, j), (1, l)] y →
          φ ρ ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
            HalfGen.cod (fun _ => halfRel k Q) () [i, j, l] (y.map Prod.snd) := by
  let φ : PreCell k (Letter I) (Gen I X Ex) →ₐ[k] PreCell k I (HalfGen I) :=
    FreeAlgebra.lift k fun l : Layer (Letter I) (Gen I X Ex) =>
      Sum.elim (fun p : I × X => halfDot k (l.1.map Prod.snd) p.1 (l.2.2.map Prod.snd))
        (Sum.elim (fun p : I × I × X =>
          halfCross k (l.1.map Prod.snd) p.1 p.2.1 (l.2.2.map Prod.snd)) fun _ => 0) l.2.1
  have hmap : ∀ u : List I, (u.map (Prod.mk (1 : ℤˣ))).map Prod.snd = u := fun u => by
    simp [List.map_map, Function.comp_def]
  have hdot : ∀ (lam : X) (u : List I) (s : I) (v : List I),
      φ (gen k α lam (u.map (Prod.mk 1)) (Gen.dot s) (v.map (Prod.mk 1))) =
        halfDot k u s v := fun lam u s v => by
    simp only [φ, gen, FreeAlgebra.lift_ι_apply, Gen.dot, Sum.elim_inl, hmap]
  have hcross : ∀ (lam : X) (u : List I) (s t : I) (v : List I),
      φ (gen k α lam (u.map (Prod.mk 1)) (Gen.cross s t) (v.map (Prod.mk 1))) =
        halfCross k u s t v := fun lam u s t v => by
    simp only [φ, gen, FreeAlgebra.lift_ι_apply, Gen.cross, Sum.elim_inl, Sum.elim_inr, hmap]
  refine ⟨φ, hdot, hcross, ?_⟩
  intro lam i j l y ρ hρ
  have hR : ∀ x y, halfRel k Q x y ⊆ (fun (_ : Unit) => halfRel k Q) () x y :=
    fun _ _ => subset_rfl
  rcases hρ with ⟨_, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ | ⟨_, _, _, hx, -, -⟩ | ⟨_, hx, -, -⟩ |
    ⟨_, hx, -, -⟩ | ⟨i', j', l', hil, hx, rfl, rfl⟩ | ⟨i', j', hx, rfl, rfl⟩ | ⟨_, hx, -, -⟩ |
    ⟨_, hx, -, -⟩
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · simp at hx
  · obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ l = l' := by simpa using hx
    have e1 : φ (gen k α lam [] (Gen.cross i j) [(1, l)]) = halfCross k [] i j [l] :=
      hcross lam [] i j [l]
    have e2 : φ (gen k α lam [(1, j)] (Gen.cross i l) []) = halfCross k [j] i l [] :=
      hcross lam [j] i l []
    have e3 : φ (gen k α lam [] (Gen.cross j l) [(1, i)]) = halfCross k [] j l [i] :=
      hcross lam [] j l [i]
    have e4 : φ (gen k α lam [(1, i)] (Gen.cross j l) []) = halfCross k [i] j l [] :=
      hcross lam [i] j l []
    have e5 : φ (gen k α lam [] (Gen.cross i l) [(1, j)]) = halfCross k [] i l [j] :=
      hcross lam [] i l [j]
    have e6 : φ (gen k α lam [(1, l)] (Gen.cross i j) []) = halfCross k [l] i j [] :=
      hcross lam [l] i j []
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, e1, e2, e3, e4, e5, e6]
    exact halfRel_mem_ideal hR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, l, Or.inl hil, rfl, rfl, rfl⟩)))))))
  · obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ j = j' ∧ i' = l := by
      simpa [and_assoc, eq_comm] using hx
    have e1 : φ (gen k α lam [] (Gen.cross i j) [(1, i)]) = halfCross k [] i j [i] :=
      hcross lam [] i j [i]
    have e2 : φ (gen k α lam [(1, j)] (Gen.cross i i) []) = halfCross k [j] i i [] :=
      hcross lam [j] i i []
    have e3 : φ (gen k α lam [] (Gen.cross j i) [(1, i)]) = halfCross k [] j i [i] :=
      hcross lam [] j i [i]
    have e4 : φ (gen k α lam [(1, i)] (Gen.cross j i) []) = halfCross k [i] j i [] :=
      hcross lam [i] j i []
    have e5 : φ (gen k α lam [] (Gen.cross i i) [(1, j)]) = halfCross k [] i i [j] :=
      hcross lam [] i i [j]
    have e6 : φ (gen k α lam [(1, i)] (Gen.cross i j) []) = halfCross k [i] i j [] :=
      hcross lam [i] i j []
    have e7 : φ (gen k α lam [] (Gen.dot i) [(1, j), (1, i)]) = halfDot k [] i [j, i] :=
      hdot lam [] i [j, i]
    have e8 : φ (gen k α lam [(1, i)] (Gen.dot j) [(1, i)]) = halfDot k [i] j [i] :=
      hdot lam [i] j [i]
    have e9 : φ (gen k α lam [(1, i), (1, j)] (Gen.dot i) []) = halfDot k [i, j] i [] :=
      hdot lam [i, j] i []
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, KLRAlgebra.map_divDiff, map_one,
      e1, e2, e3, e4, e5, e6, e7, e8, e9]
    by_cases hij : i = j
    · subst hij
      have h0 : KLRAlgebra.divDiff (Q i i) 1 (halfDot k [] i [i, i]) (halfDot k [i] i [i])
          (halfDot k [i, i] i []) = 0 := by
        simp [KLRAlgebra.divDiff, hQ i]
      rw [h0, sub_zero]
      exact halfRel_mem_ideal hR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, i, i, Or.inr ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)))))))
    · exact halfRel_mem_ideal hR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, j, hij, rfl, rfl, rfl⟩)))))))
  · simp at hx
  · simp at hx

end CoreHalf

section Gradings

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The dots and the crossings of `A` are homogeneous for the grading of `A`, with the degrees
of Rouquier: `2 d_i` for the dot on `E_i` and `-d_i a_ij` for the crossing of `E_i` and `E_j`. -/
theorem A_dot_cross_mem_deg (i j : I) (lam : X) :
    A.dot k α h Q i lam ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _ (2 * (C.d i : ℤ)) ∧
      A.cross k α h Q i j lam ∈
        (A.grading k α h Q C hα hQ0 hQ).deg _ _ (-((C.d i : ℤ) * C.cartan i j)) := by
  refine ⟨?_, ?_⟩
  · rw [A.dot_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [] i [])
  · rw [A.cross_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart C h (invDeg C h) lam [] i j [])

/-- The cup `η_{i,λ}` and the cap `ε_{i,λ}` of `A` are homogeneous for the grading of `A`, with
the degrees of Rouquier: `d_i (1 + ⟨h_i, λ⟩)` for the cup and `d_i (1 - ⟨h_i, λ⟩)` for the
cap. -/
theorem A_unit_counit_mem_deg (i : I) (lam : X) :
    A.unit k α h Q i lam ∈
        (A.grading k α h Q C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam)) ∧
      A.counit k α h Q i lam ∈
        (A.grading k α h Q C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 - h i lam)) := by
  refine ⟨?_, ?_⟩
  · rw [A.unit_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_unit_mem_homogeneousPart C h (invDeg C h) lam [] i [])
  · rw [A.counit_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_counit_mem_homogeneousPart C h (invDeg C h) lam [] i [])

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The dots and the crossings of `U` are homogeneous for the grading of `U`, with the degrees
of Khovanov and Lauda: `i · i = 2 d_i` for the dot on `E_i` and `-(i · j) = -d_i a_ij` for the
crossing of `E_i` and `E_j`. -/
theorem U_dot_cross_mem_deg (i j : I) (lam : X) :
    U.dot k α h Q c i lam ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (2 * (C.d i : ℤ)) ∧
      U.cross k α h Q c i j lam ∈
        (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (-((C.d i : ℤ) * C.cartan i j)) := by
  refine ⟨?_, ?_⟩
  · rw [U.dot_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
  · rw [U.cross_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart C h (leftDeg C h) lam [] i j [])

/-- The cup `η_{i,λ}` and the cap `ε'_{i,λ}` of `U` are homogeneous for the grading of `U`, of
the degree `d_i (1 + ⟨h_i, λ⟩)` of Khovanov and Lauda. -/
theorem U_unit_lcounit_mem_deg (i : I) (lam : X) :
    U.unit k α h Q c i lam ∈
        (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam)) ∧
      U.lcounit k α h Q c i lam ∈
        (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam)) := by
  refine ⟨?_, ?_⟩
  · rw [U.unit_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_unit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
  · rw [U.lcounit_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_lcounit_mem_homogeneousPart lam [] i [])

/-- The cap `ε_{i,λ}` and the cup `η'_{i,λ}` of `U` are homogeneous for the grading of `U`, of
the degree `d_i (1 - ⟨h_i, λ⟩)` of Khovanov and Lauda. -/
theorem U_counit_lunit_mem_deg (i : I) (lam : X) :
    U.counit k α h Q c i lam ∈
        (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 - h i lam)) ∧
      U.lunit k α h Q c i lam ∈
        (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 - h i lam)) := by
  refine ⟨?_, ?_⟩
  · rw [U.counit_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
  · rw [U.lunit_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_lunit_mem_homogeneousPart lam [] i [])

end Gradings

section Grassmannian
variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

/-- With the cups `η'` divided and the caps `ε'` multiplied by the bubble parameters of their
regions, which makes the bubbles of degree zero `1`, the two sideways crossings of different
colours compose to the scalar `t_ji`, the coefficient of `u ^ (-⟨h_j, α_i⟩)` in `Q j i`, on
`E_i F_j` and on `F_j E_i`: the mixed relations in the normalisation with bubbles `1`. -/
theorem U_sigma_mul_rescaled_sigma' (hc : IsBubbleCompatible α h Q c) (i j : I) (hij : i ≠ j)
    (lam : X) :
    let t : k := (Q j i).coeff (Finsupp.single 0 (-h j (α i)).toNat)
    let s' : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
      ((((c lam j)⁻¹ : kˣ) : k) • gen k α lam [(-1, j), (1, i)] (Gen.lunit j) []) *
        gen k α lam [(-1, j)] (Gen.cross i j) [(-1, j)] *
        ((c (wordAct (act α) [(1, i), (-1, j)] lam) j : k) •
          gen k α lam [] (Gen.lcounit j) [(1, i), (-1, j)])
    sigma k α lam i j * s' - t • 1 ∈
        ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
          lam [(1, i), (-1, j)] [(1, i), (-1, j)] ∧
      s' * sigma k α lam i j - t • 1 ∈
        ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
          lam [(-1, j), (1, i)] [(-1, j), (1, i)] := by
  intro t s'
  have h1 : wordAct (act α) [(1, i), (-1, j)] lam = lam - α j + α i := by
    simp [wordAct]
  have h2 : c (lam - α j) j = c lam j := by
    simpa using (hc.1 (lam - α j) j).symm
  have h3 : (c (wordAct (act α) [(1, i), (-1, j)] lam) j : k) = t * c lam j := by
    rw [h1, hc.2 (lam - α j) j i (Ne.symm hij), h2]
  have hs : s' = t • sigma' k α lam i j := by
    simp only [s', sigma', h3, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_assoc t, Units.mul_inv, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hs, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ _ (extendedRel_mem_ideal (fun _ _ _ => Set.subset_union_right)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))
  · rw [hs, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ _ (extendedRel_mem_ideal (fun _ _ _ => Set.subset_union_right)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))))

/-- The mate of the crossing `τ_ij` on `F_i F_j 1_λ` under the cups `η` and the caps `ε`. -/
def mate (i j : I) (lam : X) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
    gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
    gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
    gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
    gen k α lam [(-1, j), (-1, i)] (Gen.counit j) []

/-- The mate of the crossing `τ_ij` on `F_i F_j 1_λ` under the cups `η'`, divided by the bubble
parameters of their regions, and the caps `ε'`, multiplied by them. -/
def rescaledMate (i j : I) (lam : X) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  ((((c lam i)⁻¹ : kˣ) : k) • gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) []) *
    ((((c (lam - α i) j)⁻¹ : kˣ) : k) •
      gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)]) *
    gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
    ((c (lam - α j) j : k) • gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)]) *
    ((c (lam - α i - α j) i : k) • gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)])

/-- With the cups `η'` divided and the caps `ε'` multiplied by the bubble parameters of their
regions, the two mates of the crossing `τ_ij` on `F_i F_j` differ by the scalars `t_ij`, `t_ji`:
with `X` the mate under `η`, `ε` and `Y` that under the rescaled `η'`, `ε'`, one has
`t_ij Y = t_ji X`. This is the `Q`-cyclicity of Cautis and Lauda and of Webster, where the bubbles
of degree zero are `1`. -/
theorem U_rescaled_cross_cyclic (hc : IsBubbleCompatible α h Q c) (i j : I) (hij : i ≠ j)
    (lam : X) :
    let tij : k := (Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat)
    let tji : k := (Q j i).coeff (Finsupp.single 0 (-h j (α i)).toNat)
    tij • rescaledMate k α c i j lam - tji • mate k α i j lam ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
        lam [(-1, i), (-1, j)] [(-1, j), (-1, i)] := by
  intro tij tji
  have hj : c (lam - α j) j = c lam j := by simpa using (hc.1 (lam - α j) j).symm
  have hi : (c lam i : k) = tij * c (lam - α i - α j) i := by
    have e := hc.2 (lam - α i - α j) i j hij
    have e' : c (lam - α i) i = c lam i := by simpa using (hc.1 (lam - α i) i).symm
    rw [sub_add_cancel, e'] at e
    exact e
  have hjt : (c lam j : k) = tji * c (lam - α i) j := by
    have e := hc.2 (lam - α i) j i (Ne.symm hij)
    rwa [sub_add_cancel] at e
  have hY : tij • rescaledMate k α c i j lam = tji •
      (gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
        gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
        gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
        gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
        gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)]) := by
    simp only [rescaledMate, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [hj, hjt]
    linear_combination (tji * (((c (lam - α i) j)⁻¹ : kˣ) : k) * (c (lam - α i) j : k) *
        (((c lam i)⁻¹ : kˣ) : k)) * hi.symm +
      (tji * (((c (lam - α i) j)⁻¹ : kˣ) : k) * (c (lam - α i) j : k)) * Units.inv_mul (c lam i) +
      tji * Units.inv_mul (c (lam - α i) j)
  rw [hY, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [← neg_sub, Submodule.neg_mem_iff]
  exact extendedRel_mem_ideal (fun _ _ _ => Set.subset_union_right)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩))))

end Grassmannian

section DownwardStrands

/-- Conjugation along adjunctions respects differences of 2-morphisms when whiskering is
additive. -/
theorem conjugateEquiv_sub {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [LocallyPreadditive B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂) (φ ψ : l₂ ⟶ l₁) :
    Bicategory.conjugateEquiv adj₁ adj₂ (φ - ψ) =
      Bicategory.conjugateEquiv adj₁ adj₂ φ - Bicategory.conjugateEquiv adj₁ adj₂ ψ := by
  have hr : (φ - ψ) ▷ r₂ = φ ▷ r₂ - ψ ▷ r₂ := by
    rw [eq_sub_iff_add_eq, ← LocallyPreadditive.add_whiskerRight, sub_add_cancel]
  have hl : ∀ η θ : l₂ ≫ r₂ ⟶ l₁ ≫ r₂, r₁ ◁ (η - θ) = r₁ ◁ η - r₁ ◁ θ := fun η θ => by
    rw [eq_sub_iff_add_eq, ← LocallyPreadditive.whiskerLeft_add, sub_add_cancel]
  rw [conjugateEquiv_apply', conjugateEquiv_apply', conjugateEquiv_apply', hr, hl]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub]

/-- A 2-morphism to `f ≫ 𝟙 b` and its composite with the right unitor satisfy the same
commutation rule with endomorphisms of `f`. -/
theorem comp_sub_comp_rightUnitor {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    {a b : B} {f : a ⟶ b} (τ : f ⟶ f ≫ 𝟙 b) (p q : f ⟶ f) :
    (p ≫ τ - τ ≫ q ▷ 𝟙 b) ≫ (ρ_ f).hom = p ≫ τ ≫ (ρ_ f).hom - (τ ≫ (ρ_ f).hom) ≫ q := by
  simp [Preadditive.sub_comp]

/-- When `τ ; ρ ; τ = 0`, the endomorphism `τ ; ρ` of `f` squares to zero. -/
theorem comp_rightUnitor_sq {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    {a b : B} {f : a ⟶ b} (τ : f ⟶ f ≫ 𝟙 b) (h0 : τ ≫ (ρ_ f).hom ≫ τ = 0) :
    (τ ≫ (ρ_ f).hom) ≫ τ ≫ (ρ_ f).hom = 0 := by
  rw [Category.assoc, reassoc_of% h0, Limits.zero_comp]

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- In `A` the nil Hecke algebra acts on `F_i F_i` through its opposite: with `x'` the conjugate
of the dot on each strand `F_i` and `τ'` the conjugate of the crossing on `F_i F_i`, the order of
composition is reversed, so that `τ' ; x' - x' ; τ' = 1` for the dots on the two strands. -/
theorem A_conjugate_cross_comp_dot (i : I) (lam : X) :
    let adj₁ := A_adjunction k α h Q i lam
    let adj₂ := A_adjunction k α h Q i (lam + α i)
    let τ' := Bicategory.conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂)
      (A.cross k α h Q i i lam ≫ (ρ_ _).hom)
    τ' ≫ Bicategory.conjugateEquiv adj₂ adj₂ (A.dot k α h Q i (lam + α i)) ▷
          A_down k α h Q i lam -
        A_down k α h Q i (lam + α i) ◁
          Bicategory.conjugateEquiv adj₁ adj₁ (A.dot k α h Q i lam) ≫ τ' = 𝟙 _ := by
  intro adj₁ adj₂ τ'
  have hrel := A_dot_comp_cross_self k α h Q i lam
  rw [← conjugateEquiv_whiskerLeft adj₁ adj₂ adj₂, ← conjugateEquiv_whiskerRight adj₁ adj₁ adj₂,
    Bicategory.conjugateEquiv_comp, Bicategory.conjugateEquiv_comp, ← conjugateEquiv_sub,
    ← Bicategory.conjugateEquiv_id (adj₁.comp adj₂)]
  congr 1
  exact (comp_sub_comp_rightUnitor _ _ _).symm.trans hrel

/-- In `A` the conjugate of the crossing on `F_i F_i` squares to zero when `Q i i = 0`. -/
theorem A_conjugate_cross_comp_cross (i : I) (hQ : Q i i = 0) (lam : X) :
    let adj₁ := A_adjunction k α h Q i lam
    let adj₂ := A_adjunction k α h Q i (lam + α i)
    let τ' := Bicategory.conjugateEquiv (adj₁.comp adj₂) (adj₁.comp adj₂)
      (A.cross k α h Q i i lam ≫ (ρ_ _).hom)
    τ' ≫ τ' = 0 := by
  intro adj₁ adj₂ τ'
  have hrel := A_cross_comp_cross_self k α h Q i hQ lam
  rw [Bicategory.conjugateEquiv_comp]
  refine (congrArg _ (comp_rightUnitor_sq _ hrel)).trans ?_
  simpa using conjugateEquiv_sub (adj₁.comp adj₂) (adj₁.comp adj₂) 0 0

end DownwardStrands

section Powers

open KLRAlgebra (IsNilHecke)

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

/-- The weight `λ + α_i + ⋯ + α_i` with `n` summands `α_i`. -/
def up (i : I) (lam : X) : ℕ → X
  | 0 => lam
  | n + 1 => up i lam n + α i

/-- The presented 2-category underlying `A`. -/
abbrev A_presented : Type v :=
  PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
    fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y

/-- The composite `E_i ^ n 1_λ` of generating 1-morphisms of `A`. -/
def A_powE (i : I) (lam : X) :
    (n : ℕ) → ((mk lam : A_presented k α h Q) ⟶ mk (up α i lam n))
  | 0 => 𝟙 _
  | n + 1 => A_powE i lam n ≫ A.E k α h Q i (up α i lam n) _ rfl

/-- The composite `F_i ^ n` of generating 1-morphisms of `A` arriving at `λ`. -/
def A_powF (i : I) (lam : X) :
    (n : ℕ) → ((mk (up α i lam n) : A_presented k α h Q) ⟶ mk lam)
  | 0 => 𝟙 _
  | n + 1 => A.F k α h Q i _ (up α i lam n) (add_sub_cancel_right _ _) ≫ A_powF i lam n

/-- In `A` the dots and crossings of `E_i ^ n` satisfy the relations of the nil Hecke ring. -/
theorem A_isNilHecke_powE (i : I) (hQ : Q i i = 0) (lam : X) (n : ℕ) :
    IsNilHecke (blockDot (A_powE k α h Q i lam n) 1 i [] [] n)
      (blockCross (A_powE k α h Q i lam n) 1 i [] [] n) n := by
  refine isNilHecke_blockUp _ i [] [] n Q (fun _ _ _ => Set.subset_union_left) hQ ?_
  simp only [List.nil_append, List.append_nil]
  induction n with
  | zero => rfl
  | succ n ih =>
    show [(1, i)] ++ (A_powE k α h Q i lam n).1 = _
    rw [ih]; rfl

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The presented 2-category underlying `U`. -/
abbrev U_presented : Type v :=
  PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y

/-- The composite `E_i ^ n 1_λ` of generating 1-morphisms of `U`. -/
def U_powE (i : I) (lam : X) : (n : ℕ) →
    ((mk lam : U_presented k α h Q c) ⟶ mk (up α i lam n))
  | 0 => 𝟙 _
  | n + 1 => U_powE i lam n ≫ U.E k α h Q c i (up α i lam n) _ rfl

/-- In `U` the dots and crossings of `E_i ^ n` satisfy the relations of the nil Hecke ring. -/
theorem U_isNilHecke_powE (i : I) (hQ : Q i i = 0) (lam : X) (n : ℕ) :
    IsNilHecke (blockDot (U_powE k α h Q c i lam n) 1 i [] [] n)
      (blockCross (U_powE k α h Q c i lam n) 1 i [] [] n) n := by
  refine isNilHecke_blockUp _ i [] [] n Q (fun _ _ _ => Set.subset_union_left) hQ ?_
  simp only [List.nil_append, List.append_nil]
  induction n with
  | zero => rfl
  | succ n ih =>
    show [(1, i)] ++ (U_powE k α h Q c i lam n).1 = _
    rw [ih]; rfl

end Powers

section DownwardPowers

open KLRAlgebra (IsNilHecke)

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- In `A` the opposite of the nil Hecke ring acts on `F_i ^ n`: the dots and the negated
crossings of `F_i ^ n` satisfy its relations. -/
theorem A_isNilHecke_powF (i : I) (hQ : Q i i = 0) (lam : X) (n : ℕ) :
    IsNilHecke (blockDot (A_powF k α h Q i lam n) (-1) i [] [] n)
      (fun r => -blockCross (A_powF k α h Q i lam n) (-1) i [] [] n r) n := by
  have hup : ∀ m, wtUp α i lam m = up α i lam m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [wtUp, up, ih]
  have key := isNilHecke_Fb (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) Q
    (fun _ _ _ => Set.subset_union_left) i lam n hQ
  have hval : ∀ m, (A_powF k α h Q i lam m).1 = List.replicate m (-1, i) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      show (A_powF k α h Q i lam m).1 ++ [(-1, i)] = _
      rw [ih, List.replicate_succ']
  have hF := Fb_val α (invReg h) (invDom h) (invCod h)
    (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) i lam n
  have transport : ∀ (m m' : X) (e : m = m')
      (f : (mk m : A_presented k α h Q) ⟶ mk lam)
      (g : (mk m' : A_presented k α h Q) ⟶ mk lam), f.1 = g.1 →
      IsNilHecke (blockDot f (-1) i [] [] n) (fun r => -blockCross f (-1) i [] [] n r) n →
      IsNilHecke (blockDot g (-1) i [] [] n) (fun r => -blockCross g (-1) i [] [] n r) n := by
    intro m m' e f g efg hf
    subst e
    rwa [Subtype.ext efg] at hf
  exact transport _ _ (hup n) _ _ (hF.trans (hval n).symm) key

variable (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- The composite `F_i ^ n` of generating 1-morphisms of `U` arriving at `λ`. -/
def U_powF (i : I) (lam : X) :
    (n : ℕ) → ((mk (up α i lam n) : U_presented k α h Q c) ⟶ mk lam)
  | 0 => 𝟙 _
  | n + 1 => U.F k α h Q c i _ (up α i lam n) (add_sub_cancel_right _ _) ≫ U_powF i lam n

/-- In `U` the opposite of the nil Hecke ring acts on `F_i ^ n`: the dots and the negated
crossings of `F_i ^ n` satisfy its relations. -/
theorem U_isNilHecke_powF (i : I) (hQ : Q i i = 0) (lam : X) (n : ℕ) :
    IsNilHecke (blockDot (U_powF k α h Q c i lam n) (-1) i [] [] n)
      (fun r => -blockCross (U_powF k α h Q c i lam n) (-1) i [] [] n r) n := by
  have hup : ∀ m, wtUp α i lam m = up α i lam m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [wtUp, up, ih]
  have key := isNilHecke_Fb (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) Q
    (fun _ _ _ => Set.subset_union_left) i lam n hQ
  have hval : ∀ m, (U_powF k α h Q c i lam m).1 = List.replicate m (-1, i) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      show (U_powF k α h Q c i lam m).1 ++ [(-1, i)] = _
      rw [ih, List.replicate_succ']
  have hF := Fb_val α leftReg leftDom leftCod
    (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) i lam n
  have transport : ∀ (m m' : X) (e : m = m')
      (f : (mk m : U_presented k α h Q c) ⟶ mk lam)
      (g : (mk m' : U_presented k α h Q c) ⟶ mk lam), f.1 = g.1 →
      IsNilHecke (blockDot f (-1) i [] [] n) (fun r => -blockCross f (-1) i [] [] n r) n →
      IsNilHecke (blockDot g (-1) i [] [] n) (fun r => -blockCross g (-1) i [] [] n r) n := by
    intro m m' e f g efg hf
    subst e
    rwa [Subtype.ext efg] at hf
  exact transport _ _ (hup n) _ _ (hF.trans (hval n).symm) key

end DownwardPowers

section SourceSetting

/-- For linearly independent simple roots every family of units `t_ij`, with `t_ii = 1`, as the
coefficients of `u ^ (-⟨h_i, α_j⟩)` in the entries of `Q` has compatible bubble parameters: the
choices of scalars of the sources all give a 2-category `U`. -/
theorem exists_isBubbleCompatible_of_linearIndependent (k : Type w) [CommRing k] (α : I → X)
    (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (hli : LinearIndependent ℤ α)
    (t : I → I → kˣ) (ht₁ : ∀ i, t i i = 1)
    (ht : ∀ i j, i ≠ j →
      (Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat) = (t i j : k)) :
    ∃ c : X → I → kˣ, IsBubbleCompatible α h Q c := by
  classical
  set P := Submodule.span ℤ (Set.range α) with hP
  let r : X → P := fun μ => ⟨μ - (Submodule.Quotient.mk (p := P) μ).out, by
    rw [← Submodule.Quotient.eq]; exact (Quotient.out_eq _).symm⟩
  let ψ : I → (I →₀ ℤ) →+ Additive kˣ := fun i =>
    Finsupp.liftAddHom fun j => zmultiplesHom _ (Additive.ofMul (t i j))
  have key : ∀ μ i j, Additive.toMul (ψ i (hli.repr (r (μ + α j)))) =
      t i j * Additive.toMul (ψ i (hli.repr (r μ))) := by
    intro μ i j
    have hj : α j ∈ P := Submodule.subset_span ⟨j, rfl⟩
    have hq : Submodule.Quotient.mk (p := P) (μ + α j) = Submodule.Quotient.mk μ := by
      rw [Submodule.Quotient.eq]; simpa using hj
    have hr : r (μ + α j) = ⟨α j, hj⟩ + r μ := Subtype.ext <| by
      simp only [r, hq, Submodule.coe_add]; abel
    rw [hr, map_add, map_add, hli.repr_eq_single j ⟨α j, hj⟩ rfl, toMul_add]
    simp [ψ]
  refine ⟨fun μ i => Additive.toMul (ψ i (hli.repr (r μ))), fun μ i => ?_, fun μ i j hij => ?_⟩
  · simp only
    rw [key, ht₁, one_mul]
  · simp only
    rw [key, Units.val_mul, ht i j hij]

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  [Fact (IsBubbleCompatible α h Q c)]

/-- In the setting of Khovanov–Lauda, of Cautis–Lauda and of Webster, a Cartan datum with
`⟨h_i, α_j⟩ = a_ij`, `Q i i = 0` and `Q` homogeneous, `U` is what they define: its objects are
the weights, `E_i` raises `⟨h_i, ·⟩` by `2`, the dot has degree `i · i`, and the crossing of two
strands of one colour squares to zero. -/
theorem U_sourceSetting (i : I) (lam : X) :
    Function.Bijective (U.obj k α h Q c) ∧ h i (lam + α i) = h i lam + 2 ∧
      U.dot k α h Q c i lam ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (C.pairing i i) ∧
      U.cross k α h Q c i i lam ≫ (ρ_ _).hom ≫ U.cross k α h Q c i i lam = 0 := by
  refine ⟨U_obj_bijective k α h Q c, by rw [map_add, hα, C.cartan_diag], ?_,
    U_cross_comp_cross_self k α h Q c i (hQ0 i) lam⟩
  have e : C.pairing i i = 2 * (C.d i : ℤ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  rw [e]
  exact (U_dot_cross_mem_deg k α h Q c C hα hQ0 hQ i i lam).1

end SourceSetting

section InducedAction

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- In `A` the dualities of the letters compose to a duality of `E_i ^ n` and `F_i ^ n`, built from
`A.E` and `A.F`, under which the dot on the strand `r` induces the dot on the strand `n - 1 - r` and
the crossing at `r` the crossing at `n - 2 - r`: this is the induced action of the opposite nil
Hecke ring on `F_i ^ n`. -/
theorem A_exists_adjunction_pow_mate (i : I) (lam : X) (n : ℕ) :
    let E := fun m => Eb α (invReg h) (invDom h) (invCod h)
      (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) i lam m
    let F := fun m => Fb α (invReg h) (invDom h) (invCod h)
      (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) i lam m
    E (n + 1) = E n ≫ A.E k α h Q i (wtUp α i lam n) (wtUp α i lam n + α i) rfl ∧
      F (n + 1) = A.F k α h Q i (wtUp α i lam n + α i) (wtUp α i lam n)
        (add_sub_cancel_right _ _) ≫ F n ∧
      ∃ adj : Bicategory.Adjunction (E n) (F n),
        (∀ r < n, conjugateEquiv adj adj (blockDot (E n) 1 i [] [] n r) =
          blockDot (F n) (-1) i [] [] n (n - 1 - r)) ∧
        ∀ r, r + 1 < n → conjugateEquiv adj adj (blockCross (E n) 1 i [] [] n r) =
          blockCross (F n) (-1) i [] [] n (n - 2 - r) :=
  ⟨rfl, rfl, adjB Q (fun _ _ _ => Set.subset_union_left) i lam n,
    fun r hr => conjugateEquiv_blockDot Q _ i lam n r hr,
    fun r hr => conjugateEquiv_blockCross Q _ i lam n r hr⟩

end InducedAction

section Parameters

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c c' : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)] [Fact (IsBubbleCompatible α h Q c')]

/-- The bubble parameters do not matter: for `c`, `c'` compatible with the same `Q` the functors
that fix the dots and the crossings and multiply the cups `η'` by `c / c'` are bijective on
2-morphisms and on 1-morphisms. So every `U` is the one with bubbles of degree zero equal to `1`
as soon as the parameters `1` are compatible with `Q`. -/
theorem U_bubbleParameter_harmless (lam mu : X) :
    let F : ∀ l m : X, (U.obj k α h Q c l ⟶ U.obj k α h Q c m) ⥤
        (U.obj k α h Q c' l ⟶ U.obj k α h Q c' m) :=
      (rescaling_bubbleScale (Fact.out : IsBubbleCompatible α h Q c)
        (Fact.out : IsBubbleCompatible α h Q c')).homFunctor
    (∀ f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu, ((F lam mu).obj f).1 = f.1) ∧
      (∀ f g : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu,
        Function.Bijective ((F lam mu).map : (f ⟶ g) → _)) ∧
      (∀ i, (F lam (lam + α i)).map (U.dot k α h Q c i lam) = U.dot k α h Q c' i lam) ∧
      ∀ i, (F lam lam).map (U.lunit k α h Q c i lam) =
        ((c lam i * (c' lam i)⁻¹ : kˣ) : k) • U.lunit k α h Q c' i lam := by
  intro F
  refine ⟨fun _ => rfl, fun f g => bijective_homMap_bubbleScale
    (Fact.out : IsBubbleCompatible α h Q c) (Fact.out : IsBubbleCompatible α h Q c')
    lam f.1 g.1, fun i => ?_, fun i => ?_⟩
  · rw [U.dot_eq_cell, U.dot_eq_cell]
    exact Hom₂.mk_congr (rescale_bubbleScale_dot c c' lam [] [] i)
  · rw [U.lunit_eq_cell, U.lunit_eq_cell]
    exact Hom₂.mk_congr (rescale_bubbleScale_lunit c c' lam [] [] i)

end Parameters

section QuiverHeckeDown

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the strand `F_i` from `μ` to `λ` is right adjoint to the strand `E_i` from `λ` to `μ`,
with the unit `η` and the counit `ε`; the weights are named, with a proof of `μ - α_i = λ`. -/
noncomputable abbrev U_adjTo (i : I) {lam mu : X} (hw : mu - α i = lam) :
    Bicategory.Adjunction (U.E k α h Q c i lam mu (sub_eq_iff_eq_add.1 hw).symm)
      (U.F k α h Q c i mu lam hw) :=
  adjTo (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (Q := Q)
    (fun _ _ _ => Set.subset_union_left) i hw

/-- The adjunction between named weights is that of the generating unit and counit. -/
theorem U_adjTo_eq (i : I) (lam : X) :
    U_adjTo k α h Q c i (add_sub_cancel_right lam (α i)) = U_adjunction k α h Q c i lam := by
  have h₁ := U.unit_eq_cell k α h Q c i lam
  have h₂ := U.counit_eq_cell k α h Q c i (lam + α i)
  unfold U_adjTo adjTo U_adjunction
  congr 1
  · exact h₁.symm
  · exact h₂.symm

/-- **The strands `F_i` of `U` carry the quiver Hecke algebras for `Q′`.** Let `t_ij` be units with
`t_ii = 1`, such as the leading coefficients `t_ij` of `Q_ij`, and `Q′_ij = Q_ij / (t_ij t_ji)`. The
mates `x_i` of the dots on the `E_i` and the mates `τ_ij` of the crossings, divided by `t_ij`, are
dots on the `F_i` and crossings from `F_i F_j` to `F_j F_i` with the following relations. Here `x₁`,
`x₂`, `x₃` are the dots on the first, second and third strand from the left.

* `τ_ij ; τ_ji = Q′_ij(x₁, x₂)`, and for `i ≠ j` dots slide through `τ_ij`.
* `x₁ ; τ_ii - τ_ii ; x₂ = -1` and `x₂ ; τ_ii - τ_ii ; x₁ = 1`: the signs are opposite to those of
  the strands `E_i`.
* The two ways of crossing the three strands of `F_i F_j F_l` agree for `i ≠ l`.
* On `F_i F_j F_i` they differ by minus the divided difference of `Q′_ij` in `x₁` and `x₃`.

The weights of the regions are named, with proofs of the equations between them. -/
theorem U_exists_quiverHecke_F (t : I → I → kˣ) (ht : ∀ i, t i i = 1) :
    let Q' : I → I → MvPolynomial (Fin 2) k :=
      fun i j => (((t i j)⁻¹ * (t j i)⁻¹ : kˣ) : k) • Q i j
    let F {lam mu : X} (i : I) (hw : mu - α i = lam) := U.F k α h Q c i mu lam hw
    ∃ (x : ∀ (i : I) {lam mu : X} (hw : mu - α i = lam), F i hw ⟶ F i hw)
      (τ : ∀ (i j : I) {lam a b mu : X} (h₁ : mu - α j = b) (h₂ : b - α i = lam)
        (h₃ : mu - α i = a) (h₄ : a - α j = lam), F j h₁ ≫ F i h₂ ⟶ F i h₃ ≫ F j h₄),
      (∀ i lam, x i (add_sub_cancel_right lam (α i)) =
        conjugateEquiv (U_adjunction k α h Q c i lam) (U_adjunction k α h Q c i lam)
          (U.dot k α h Q c i lam)) ∧
      (∀ i j lam (hw : lam + α j + α i - α j = lam + α i),
        τ i j hw (add_sub_cancel_right lam (α i)) (add_sub_cancel_right (lam + α j) (α i))
            (add_sub_cancel_right lam (α j)) =
          (((t i j)⁻¹ : kˣ) : k) •
            conjugateEquiv ((U_adjunction k α h Q c i lam).comp (U_adjTo k α h Q c j hw))
              ((U_adjunction k α h Q c j lam).comp (U_adjunction k α h Q c i (lam + α j)))
              (U.cross k α h Q c i j lam ≫
                eqToHom (show (U.E k α h Q c i lam (lam + α i) rfl ≫
                    U.E k α h Q c j (lam + α i) (lam + α i + α j) rfl) ≫ eqToHom _ =
                  U.E k α h Q c i lam (lam + α i) rfl ≫ U.E k α h Q c j (lam + α i)
                    (lam + α j + α i) (add_right_comm lam (α i) (α j)) from
                  Subtype.ext (congrArg (· ++ [((1 : ℤˣ), j), (1, i)])
                    (PresentedBicategory.eqToHom_val _))))) ∧
      (∀ (i j : I) {lam a b mu : X} (h₁ : mu - α j = b) (h₂ : b - α i = lam)
        (h₃ : mu - α i = a) (h₄ : a - α j = lam),
        End.of (τ i j h₁ h₂ h₃ h₄ ≫ τ j i h₃ h₄ h₁ h₂) =
            KLRAlgebra.evalTwo (Q' i j) 1 (End.of (F j h₁ ◁ x i h₂)) (End.of (x j h₁ ▷ F i h₂)) ∧
          (i ≠ j → F j h₁ ◁ x i h₂ ≫ τ i j h₁ h₂ h₃ h₄ = τ i j h₁ h₂ h₃ h₄ ≫ x i h₃ ▷ F j h₄ ∧
            x j h₁ ▷ F i h₂ ≫ τ i j h₁ h₂ h₃ h₄ = τ i j h₁ h₂ h₃ h₄ ≫ F i h₃ ◁ x j h₄)) ∧
      (∀ (i : I) {lam a mu : X} (h₁ : mu - α i = a) (h₂ : a - α i = lam),
        F i h₁ ◁ x i h₂ ≫ τ i i h₁ h₂ h₁ h₂ - τ i i h₁ h₂ h₁ h₂ ≫ x i h₁ ▷ F i h₂ = -𝟙 _ ∧
          x i h₁ ▷ F i h₂ ≫ τ i i h₁ h₂ h₁ h₂ - τ i i h₁ h₂ h₁ h₂ ≫ F i h₁ ◁ x i h₂ = 𝟙 _) ∧
      (∀ {i j l : I}, i ≠ l → ∀ {o wi wj wl wij wil wjl m : X} (i₀ : wi - α i = o)
        (j₀ : wj - α j = o) (l₀ : wl - α l = o) (ij : wij - α j = wi) (ji : wij - α i = wj)
        (il : wil - α l = wi) (li : wil - α i = wl) (jl : wjl - α l = wj) (lj : wjl - α j = wl)
        (i₁ : m - α i = wjl) (j₁ : m - α j = wil) (l₁ : m - α l = wij),
        τ j l l₁ ij j₁ il ▷ F i i₀ ≫ (α_ _ _ _).hom ≫ F j j₁ ◁ τ i l il i₀ li l₀ ≫
            (α_ _ _ _).inv ≫ τ i j j₁ li i₁ lj ▷ F l l₀ =
          (α_ _ _ _).hom ≫ F l l₁ ◁ τ i j ij i₀ ji j₀ ≫ (α_ _ _ _).inv ≫
            τ i l l₁ ji i₁ jl ▷ F j j₀ ≫ (α_ _ _ _).hom ≫ F i i₁ ◁ τ j l jl j₀ lj l₀ ≫
              (α_ _ _ _).inv) ∧
      ∀ (i j : I) {o wi wj wij wii m : X} (i₀ : wi - α i = o) (j₀ : wj - α j = o)
        (ij : wij - α j = wi) (ji : wij - α i = wj) (ii : wii - α i = wi) (i₁ : m - α i = wij)
        (j₁ : m - α j = wii),
        End.of ((α_ _ _ _).hom ≫ F i i₁ ◁ τ i j ij i₀ ji j₀ ≫ (α_ _ _ _).inv ≫
            τ i i i₁ ji i₁ ji ▷ F j j₀ ≫ (α_ _ _ _).hom ≫ F i i₁ ◁ τ j i ji j₀ ij i₀ ≫
              (α_ _ _ _).inv) -
          End.of (τ j i i₁ ij j₁ ii ▷ F i i₀ ≫ (α_ _ _ _).hom ≫ F j j₁ ◁ τ i i ii i₀ ii i₀ ≫
            (α_ _ _ _).inv ≫ τ i j j₁ ii i₁ ij ▷ F i i₀) =
          -KLRAlgebra.divDiff (Q' i j) 1 (End.of ((F i i₁ ≫ F j ij) ◁ x i i₀))
            (End.of ((F i i₁ ◁ x j ij) ▷ F i i₀)) (End.of ((x i i₁ ▷ F j ij) ▷ F i i₀)) := by
  intro Q' F
  have hR : ∀ lam x y, coreRel k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  refine ⟨fun i _ _ hw => downDot hR i hw, fun i j _ _ _ _ h₁ h₂ h₃ h₄ =>
    downCross hR t i j h₁ h₂ h₃ h₄, fun i lam => ?_, fun i j lam hw => ?_,
    fun i j _ _ _ _ h₁ h₂ h₃ h₄ => ⟨downCross_comp_downCross hR t i j h₁ h₂ h₃ h₄, fun hij =>
      ⟨downDot_comp_downCross hR t hij h₁ h₂ h₃ h₄, downDot_comp_downCross' hR t hij h₁ h₂ h₃ h₄⟩⟩,
    fun i _ _ _ h₁ h₂ => downDot_comp_downCross_self hR t (ht i) h₁ h₂,
    fun hil => downCross_braid hR t hil,
    fun i j => downCross_braid_sub hR t (ht i)⟩
  · rw [← U_adjTo_eq, U.dot_eq_cell]
    rfl
  · rw [← U_adjTo_eq, ← U_adjTo_eq, ← U_adjTo_eq]
    exact downCross_eq hR t i j lam hw

end QuiverHeckeDown

end KacMoody.Sanity
