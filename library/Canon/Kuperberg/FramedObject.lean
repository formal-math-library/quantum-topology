/-
Kuperberg's invariant of framed 3-manifolds for a Hopf object, as a relation.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Kuperberg.FramedObject.SignOrdering
import Canon.Kuperberg.FramedObject.TypedIntegrals
import Canon.Kuperberg.Presentation
import Canon.Manifold.FramingHomotopy
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Kuperberg's invariant of framed 3-manifolds for a Hopf object

Let `H` be a Hopf object of a symmetric monoidal category which is linear over a field `k`, with
a system of integrals and cointegrals of some type `L`, an invertible object
(`Kuperberg.TypedIntegrals`). Kuperberg's rule attaches to a framed Heegaard diagram `D` of genus
`g` an endomorphism of the tensor power `L^g`: a twisted cointegral for every lower circle, a
twisted integral for every upper circle, a power of the antipode times a power of the tilt for every
crossing, all contracted along the diagram (`Kuperberg.TypedIntegrals.contraction`). The quantity
`#(D, H)` is the scalar by which it acts, if the circles are listed in their canonical sign-ordering
(`Kuperberg.IsSignOrdered`). The indices and exponents are the rotation and twist numbers of the
framing along the circles (`Kuperberg.IsFramedHeegaardCode`).

A framed diagram stands for a framing of the whole manifold: the framing on the Heegaard
surface is extended over the two handlebodies in a prescribed way
(`Kuperberg.IsPresentedFraming`). The scalar of the diagram is meant for this framing and for the
framings homotopic to it.

## Main definitions

* `Kuperberg.Integrals.IsDiagramValue.IsCodeValue P k lower upper n t z`: the scalar `z` is
  what the rule gives for the numbers of a framed diagram.
* `Kuperberg.Integrals.IsDiagramValue P k o F H₁ H₂ α β z`: the scalar `z` is `#(D, H)` for the
  Heegaard diagram `D = (α, β)` on `(H₁, H₂)` framed by the framing `F`, and for the Hopf object
  with the system `P` of integrals of any type.
* `Kuperberg.TypedIntegrals.IsFramedValue P k o F z`: the scalar `z` is a value of Kuperberg's
  invariant of the closed 3-manifold with orientation `o` and framing `F`: the scalar of a
  framed diagram which presents a framing homotopic to `F`.
* `Kuperberg.Integrals.IsFramedValue P k o F z`: the same for integrals `H ⟶ 𝟙_ C`.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff HopfObj

universe v u

namespace Kuperberg

/-- A system of integrals which are morphisms to and from the unit object, as a system of
integrals of type `𝟙_ C`. -/
def Integrals.typed {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
    [HopfObj H] (P : Integrals H) : TypedIntegrals H (𝟙_ C) where
  rightIntegral := P.rightIntegral
  leftIntegral := P.leftIntegral
  rightCointegral := P.rightCointegral
  leftCointegral := P.leftCointegral
  exists_inverse := ⟨𝟙_ C, ⟨λ_ (𝟙_ C)⟩⟩
  comul_rightIntegral := by
    rw [← cancel_mono (λ_ H).hom]
    simpa [← unitors_inv_equal] using P.comul_rightIntegral
  comul_leftIntegral := by
    rw [← cancel_mono (ρ_ H).hom]
    simpa [← unitors_equal] using P.comul_leftIntegral
  rightCointegral_mul := by
    rw [← cancel_epi (λ_ H).inv]
    simpa [← unitors_equal] using P.rightCointegral_mul
  leftCointegral_mul := by
    rw [← cancel_epi (ρ_ H).inv]
    simpa [← unitors_inv_equal] using P.leftCointegral_mul
  rightCointegral_rightIntegral := P.rightCointegral_rightIntegral
  leftCointegral_rightIntegral := P.leftCointegral_rightIntegral
  rightCointegral_leftIntegral := P.rightCointegral_leftIntegral

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {L : C}
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]

namespace Integrals

/-- The difference `θ_l - θ_u` of the rotations of the lower and of the upper circle between their
base points and a crossing, where `θ_u` counts the half turn `-1/2` at the base point of the upper
circle. Here `n / 2 + 1/4` is the difference of the rotations from just after the two base points,
so `n` is the integer of the crossing in `Kuperberg.IsFramedHeegaardCode`. -/
noncomputable def IsDiagramValue.rotationDifference (n : ℤ) : ℝ :=
  n / 2 + 1 / 4 + 1 / 2

/-- The scalar `z` is the scalar of Kuperberg's rule for the numbers of a framed Heegaard
diagram of genus `g` with the crossings `0, …, c - 1`: the lower circle `i` has the total
rotation `(lower i).1` and meets the crossings of the list `(lower i).2` in this order, the
upper circle `j` likewise, and the crossing `x` has the integers `n x` and `t x`.

The conditions: there are the phase elements `a` and `α` of the system of integrals `P`, the
antipode `S` and the tilt `T = S⁻² ∘ Ad*_α` as automorphisms of `H`, where
`Ad*_α x = α(x₁) x₂ α(𝒮 x₃)`, integers `el i` with `el i - 1/2 = (lower i).1`, integers `mu j` with
`mu j - 1/2 = -(upper j).1` and integers `s x` with `s x = 2 (θ_l - θ_u) - 1/2`, where `θ_l - θ_u`
is the difference `Kuperberg.Integrals.IsDiagramValue.rotationDifference` of the rotations at the
crossing `x`; and the contraction `Kuperberg.TypedIntegrals.contraction` is `z` times the identity.
In it the lower circle `i` carries the twisted cointegral of index `el i`, the source's `e_θ` for
its total rotation `θ`, and the list `(lower i).2`, so that the first factor of its coproduct goes
to its first crossing; the upper circle `j` carries the twisted integral of index `mu j`, the
source's `μ_{-θ}`, and the list `(upper j).2`; and the crossing `x` carries `S ^ (s x) ∘ T ^ (t x)`.
A total rotation which is not a half-integer has no scalar. -/
def IsDiagramValue.IsCodeValue (P : TypedIntegrals H L) (k : Type*) [Field k] [Linear k C] {g c : ℕ}
    (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ) (z : k) : Prop :=
  ∃ (a : 𝟙_ C ⟶ H) (α : H ⟶ 𝟙_ C) (S T : Aut H) (el mu : Fin g → ℤ) (s : Fin c → ℤ),
    P.IsPhase a ∧ P.IsDualPhase α ∧
    S.hom = 𝒮 ∧ T.hom = coadjointEnd α (𝒮 ≫ α) ≫ (S ^ (-2 : ℤ)).hom ∧
    (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧
    (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
    (∀ x, (s x : ℝ) = 2 * IsDiagramValue.rotationDifference (n x) - 1 / 2) ∧
    ∃ h, P.contraction a α (fun x => (T ^ t x).hom ≫ (S ^ s x).hom)
      (List.ofFn fun i => (el i, (lower i).2)) (List.ofFn fun j => (mu j, (upper j).2)) h =
        z • eqToHom (by simp)

open scoped Classical in
/-- The scalar `z` is Kuperberg's quantity `#(D, H)` for the framed Heegaard diagram `D`: the
Heegaard diagram `(α, β)` on the splitting `(H₁, H₂)` of the closed 3-manifold `M` with
orientation `o`, framed by the framing `F` of `M`; and for the Hopf object `H` with the system `P`
of integrals and cointegrals of type `L`, in a symmetric monoidal category which is linear over the
field `k`. Of the exponents `2 (θ_l - θ_u) - 1/2 + m` of the antipode, with the rotations from just
after the base points, only `m = 1` gives every framed manifold exactly one value, by
`FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff`, and this is the exponent here.
For `m = 0` the 3-sphere has the values `1` and `-1`, by
`FurtherProofs.KuperbergExponent.isShiftedValue_one_and_neg_one`.

Convention: Sources differ on S's exponent: p.30 prints 2(θl−θu)−1/2; here +1/2, as on p.31: a digon with θl−θu=n±1/4 has S^{2n+1}, S^{2n}, which cancel (with −1/2 they do not). Lists follow the arrows. Negative powers are inverses. Even integrals (ordinary Hopf algebras): σ=1 (p.22). e_n, μ_n: p.27. With the half turn −1/2 of b₁ at its base point, on which p.30 is silent, counted in θu, the exponent is the printed one.

For the Hopf object of a finite-dimensional Hopf algebra, with any system of integrals of any type,
these scalars are those of `Kuperberg.IsFramedValue`, by
`Kuperberg.TypedIntegrals.isDiagramValue_iff_isFramedValue`; for every Hopf object they are the same
for all systems of integrals, by `Kuperberg.TypedIntegrals.isDiagramValue_iff`. Odd integrals are
allowed: for the exterior algebra of a line, a Hopf superalgebra, the scalar of a diagram with
smooth circles is the order of the first homology group of `M`, or `0` if this group is infinite, by
`AdditionalLemmas.Hennings.isDiagramValue_exteriorLine_iff`.

See more: kuperberg-noninvolutory-hopf p.30
See more: kuperberg-noninvolutory-hopf p.31
See more: kuperberg-noninvolutory-hopf p.32
This means: `M` is compact and has no boundary, `F` is a framing of `M` for `o`, and there are names
`0, …, c - 1` for the crossings of the diagram, numbers `lower`, `upper`, `n`, `t` and a scalar `σ`
such that
* the numbers are those of the diagram framed by `F` (`Kuperberg.IsFramedHeegaardCode`): the
  total rotation `θ` and the list of the crossings, in the order of travel, of every lower
  circle `α i` and of every upper circle `β j`, and the two integers
  `n x = 2 (θ_l - θ_u) - 1/2` and `t x = φ_l - φ_u` of every crossing `x`, where `θ_l` and `θ_u`
  are the rotations from just after the base points to `x`;
* two integrals of type `L` change places with the scalar `σ`: the symmetry of `L ⊗ L` is `σ` times
  the identity;
* `z` is the scalar of the rule for these numbers (`Kuperberg.Integrals.IsDiagramValue.IsCodeValue`)
  if the order `α 0, β 0, α 1, β 1, …` of the circles belongs to their canonical sign-ordering
  (`Kuperberg.IsSignOrdered`), and `σ z` is this scalar otherwise. In the rule the lower circle
  `α i` carries the twisted cointegral `e_θ`, the upper circle `β j` the twisted integral `μ_{-θ}`
  (p. 27), and the crossing `x` carries `𝒮 ^ s ∘ T ^ (t x)` with `s = 2 (θ_l - θ_u) - 1/2`.

In the exponent `s` the rotation `θ_u` counts the half turn `-1/2` at the base point of the upper
circle, so that `s = n x + 1`. At a base point the combing is singular: on the circle it points away
from the base point on both sides, and the tangent turns by half a turn against it on the way
through this point. The source does not say whether the rotation from the base point to a crossing
counts this half turn.

The two crossings of a lower and an upper circle which bound a digon decide it. Between them the
circles run side by side, so the rotations from just after the base points differ by `n + 1/4` at
one crossing and by `n - 1/4` at the other, for an integer `n`. The proof of invariance (p. 31)
removes the digon with the powers `𝒮 ^ (2 n + 1)` and `𝒮 ^ (2 n)` by the law of the antipode. When
no half turn is counted, the printed exponent gives the powers `𝒮 ^ (2 n)` and `𝒮 ^ (2 n - 1)`, and
the scalar changes.

For a Hopf algebra `L` is the unit object, `σ = 1`, and the order of the circles plays no role. For
an exterior algebra of odd dimension, as a Hopf object of super vector spaces, `L` is the odd line
and `σ = -1`.

The exponents of a crossing may be negative. The antipode and the tilt enter as automorphisms of
`H`, and for a Hopf object with a system of integrals of any type they always are
(`Supplements.TypedSystem.existsUnique_antipode_tilt`).

No invariance under moves of the diagram or under homotopies of the framing is part of the
definition, and no scalar need exist: for that the endomorphism of `L^g` has to be a multiple of the
identity. -/
def IsDiagramValue (P : TypedIntegrals H L) (k : Type*) [Field k] [Linear k C]
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : k) : Prop :=
  CompactSpace M ∧ BoundarylessManifold I M ∧ Manifold.IsFraming o F ∧
  ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ) (σ : k),
    IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t ∧
    (β_ L L).hom = σ • 𝟙 (L ⊗ L) ∧
    IsDiagramValue.IsCodeValue P k lower upper n t
      (if IsSignOrdered o H₁ H₂ α β then z else σ * z)

end Integrals

/-- The scalar `z` is a *value of Kuperberg's invariant* `#(M, f; H)` for the closed 3-manifold
`M` with orientation `o` and the framing `F`, and for the Hopf object `H` with the system `P` of
integrals and cointegrals of any type, in a `k`-linear symmetric monoidal category: `z` is the
scalar `#(D, H)` of some framed Heegaard diagram `D` which presents a framing homotopic to `F`.
Every framing of a closed connected 3-manifold is presented by such diagrams, and if `End 𝟙 = k`
they all have the same one, by `AdditionalLemmas.Hennings.existsUnique_isFramedValue`; no value depends
on `P` (`Kuperberg.TypedIntegrals.isFramedValue_iff`). This is true for no other exponent of the
antipode, by `FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff`: with the printed
one and no half turns the 3-sphere has the values `1` and `-1`, by
`FurtherProofs.KuperbergExponent.isShiftedValue_one_and_neg_one`.

Convention: On the ball B₂ p.12 takes the fictitious combing ½(b_L+b_R) of p.6. So D presents a mean (F'+G)/2, b_L in F', b_R in G. The source is silent which framing names it: here F'≃F, so #(S³)=1 (p.1); by G all z get q^±1 (p.33). S's exponent: +1/2 (p.31); with −1/2 (p.30) z is no invariant. z: a relation. In full: z a relation (unique: Thm 4.1). S's exponent: +1/2 (p.31); with −1/2 (p.30) z is no invariant. Even integrals: σ=1. D frames M by a mean (F'+G)/2 of b_L, q↦qi, and b_R in a ball (pp.6,12), half a degree off honest framings. F≃F' names it: Lie-framed S³ has #=1 (p.1); by G all z get q^±1 (p.33). The printed exponent 2(θl−θu)−1/2 gives the same powers when θu counts the half turn −1/2 of b₁ at its base point, on which p.30 is silent.

For the exterior algebra of a line, with its odd integrals, the value is the order of the first
homology group of `M`, or `0` if this group is infinite, by
`AdditionalLemmas.Hennings.isFramedValue_exteriorLine_iff`, as the source finds (p. 34).

See more: kuperberg-noninvolutory-hopf p.30
See more: kuperberg-noninvolutory-hopf p.1
See more: kuperberg-noninvolutory-hopf p.11
See more: kuperberg-noninvolutory-hopf p.31
See more: kuperberg-noninvolutory-hopf p.10
See more: kuperberg-noninvolutory-hopf p.12
Which framing a diagram presents: in the ball around the singularity of index `2` its vector field
is the ambidextrous one of the 3-sphere, the formal mean of the left-invariant field `b_L` and the
right-invariant field `b_R` (p. 12), whose degrees differ by one (p. 6). So a diagram presents the
mean `(F' + G) / 2` of two frame fields, and the source leaves open which framing in the strict
sense it stands for; it only fixes `#(S³) = 1`. Here the mean is named by its member `F'` with
`b_L`, so that the 3-sphere, framed as a Lie group, has the value `1`. Named by the other member
`G`, the values of all framings of all manifolds would be multiplied by the scalar `q` of a spiral
(p. 33, `Supplements.smul_id_eq_of_isPresentedFraming`), so nothing but names depends on the
choice.

This means: there are a Heegaard diagram `(α, β)` of some genus `g` on a Heegaard splitting
`(H₁, H₂)` of `M` (the two handlebodies cover `M`, so `M` is connected) and two frame fields `F'`
and `G` such that
* `F` is homotopic to `F'` through framings for `o` (`Manifold.FramingHomotopic`);
* the mean of `F'` and `G` is presented by the framed Heegaard diagram `D` which consists of
  `(α, β)` and of the restriction of `F'` to the Heegaard surface (`Kuperberg.IsPresentedFraming`);
* `z` is the scalar of `D` (`Kuperberg.Integrals.IsDiagramValue`). In particular `M` is compact and
  has no boundary.

A framing is a homotopy class of frame fields, and the relation depends on `F` through its class
only. No invariance under moves of the diagram is part of the definition (it is Theorem 4.1), and no
scalar need exist. -/
def TypedIntegrals.IsFramedValue (P : TypedIntegrals H L) (k : Type*) [Field k] [Linear k C]
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) : Prop :=
  ∃ (F' G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (g : ℕ) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M),
    Manifold.FramingHomotopic o F F' ∧ IsPresentedFraming o F' G H₁ H₂ α β ∧
      Integrals.IsDiagramValue P k o F' H₁ H₂ α β z

/-- The scalar `z` is a value of Kuperberg's invariant of the closed 3-manifold `M` with orientation
`o` and framing `F`, for a system `P` of integrals `H ⟶ 𝟙_ C` and cointegrals `𝟙_ C ⟶ H`, as a Hopf
algebra has them: a value for `P` as a system of type `𝟙_ C`, in the sense of
`Kuperberg.TypedIntegrals.IsFramedValue`. If `M` is connected and the endomorphisms of the unit are
the scalars, it has exactly one value, by `AdditionalLemmas.Hennings.existsUnique_isFramedValue`. With
another exponent of the antipode the values are unique only if they are these, by
`FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff_isFramedValue`. For a Hopf
algebra the value is that of `Kuperberg.IsFramedManifoldValue`, by
`Kuperberg.TypedIntegrals.isFramedValue_iff_isFramedManifoldValue`.

Convention: On the ball B₂ p.12 takes the fictitious combing ½(b_L+b_R) of p.6. So a diagram presents a mean (F'+G)/2, b_L in F', b_R in G. The source is silent which framing names it: here F'≃F, so #(S³)=1 (p.1); by G all z get q^±1 (p.33). Even integrals: σ=1. θu: half turn counted. In full: p.1 gives honest framings a value, diagrams present means only (pp.6,12): (F'+G)/2, equal but for a ball with b_L, q↦qi, in F' and b_R in G. The source is silent which framing names a mean: here F', one to one, so #(S³)=1 (p.1); by G all get one factor q. Even integrals: σ=1. θu: half turn counted. So S's exponent is 2(θl−θu)−1/2 as p.30 prints, θu counting the half turn −1/2 of b₁ at its base point, on which p.30 is silent; with no half turn counted it is +1/2, as on p.31, and with −1/2 one framed S²×S¹ has two values.

See more: kuperberg-noninvolutory-hopf p.30
See more: kuperberg-noninvolutory-hopf p.1
See more: kuperberg-noninvolutory-hopf p.11
See more: kuperberg-noninvolutory-hopf p.31
See more: kuperberg-noninvolutory-hopf p.10
See more: kuperberg-noninvolutory-hopf p.12 -/
def Integrals.IsFramedValue (P : Integrals H) (k : Type*) [Field k] [Linear k C]
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) : Prop :=
  P.typed.IsFramedValue k o F z

end Kuperberg
