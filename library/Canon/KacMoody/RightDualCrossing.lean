/-
The crossing 2-morphisms `σ_st` and the maps `ρ_{s,μ}` of Rouquier's 2-category `A₁`.
-/
import Canon.KacMoody.RightDual
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The 2-morphisms `σ_st` and `ρ_{s,μ}` of the 2-category `A₁`

Rouquier obtains his 2-Kac–Moody algebra `KacMoody.A` from the 2-category `KacMoody.A1` by
inverting two families of 2-morphisms: the crossings `σ_st` of a strand `E_s` with a strand
`F_t`, for `s ≠ t`, and the maps `ρ_{s,μ}` between `E_s F_s 1_μ`, `F_s E_s 1_μ` and copies of
the identity `1_μ`. This file defines `σ_st 1_μ` for all `s`, `t` and every weight `μ` as a
2-morphism of `A₁`, `KacMoody.A1.sigma`, and `ρ_{s,μ}` as a matrix of 2-morphisms of `A₁`,
`KacMoody.A1.rho`.

* `KacMoody.A1.EF k α Q s t mu nu hw` and `KacMoody.A1.FE k α Q s t mu nu hw`: the 1-morphisms
  `E_s F_t 1_μ` and `F_t E_s 1_μ` of `A₁`, from the weight `μ` to the weight
  `ν = μ + α_s - α_t`; the target is named, so that for `s = t` both are 1-morphisms from `μ`
  to `μ`.
* `KacMoody.A1.sigma k α Q s t mu nu hw`: the 2-morphism `σ_st 1_μ` from `E_s F_t 1_μ` to
  `F_t E_s 1_μ`.
* `KacMoody.A1.rhoSource k α h Q s mu` and `KacMoody.A1.rhoTarget k α h Q s mu`: the finite
  families of 1-morphisms `E_s F_s 1_μ`, `1_μ`, …, `1_μ` and `F_s E_s 1_μ`, `1_μ`, …, `1_μ`
  between which `ρ_{s,μ}` goes, as objects of the additive envelope `CategoryTheory.Mat_` of
  the category of 1-morphisms from `μ` to `μ`.
* `KacMoody.A1.rho k α h Q s mu`: the matrix `ρ_{s,μ}`.
-/

universe u v w

open CategoryTheory PresentedBicategory

namespace KacMoody.A1

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The 1-morphism `E_s F_t 1_μ` of `A₁`, from the weight `μ` to the weight
`ν = μ + α_s - α_t`: the word `E_s F_t`, in which `F_t` acts first. -/
def EF (s t : I) (mu nu : X) (hw : mu + α s - α t = nu) : (mk mu : A1 k α Q) ⟶ mk nu :=
  homMk [(1, s), (-1, t)] (by subst hw; simp [wordAct, weight]; abel)

/-- The 1-morphism `F_t E_s 1_μ` of `A₁`, from the weight `μ` to the weight
`ν = μ + α_s - α_t`: the word `F_t E_s`, in which `E_s` acts first. -/
def FE (s t : I) (mu nu : X) (hw : mu + α s - α t = nu) : (mk mu : A1 k α Q) ⟶ mk nu :=
  homMk [(-1, t), (1, s)] (by subst hw; simp [wordAct, weight]; abel)

/-- The crossing 2-morphism `σ_st 1_μ` of Rouquier's 2-category `A₁`, for two indices `s` and
`t` that may be equal and a weight `μ`: the 2-morphism from `E_s F_t 1_μ` to `F_t E_s 1_μ` that
is the composite `(F_t E_s ε_t) ∘ (F_t τ_ts F_t) ∘ (η_t E_s F_t)`. It is the class of the
diagram with three layers over the weight `μ`: first a unit `η_t` on the left of the strands
`E_s F_t`, then the crossing `τ_ts : E_t E_s → E_s E_t` between two strands `F_t`, then a
counit `ε_t` on the right of the strands `F_t E_s`.

See more: rouquier-2-kac-moody p.34
See more: rouquier-2-kac-moody p.35
See more: rouquier-2-kac-moody p.34
Convention: the weight `ν = μ + α_s - α_t` at which `E_s F_t 1_μ` and `F_t E_s 1_μ` end is named, so that `σ_ss 1_μ` lies between two 1-morphisms from `μ` to `μ`; the middle factor is `F_t τ_ts F_t`, with two strands `F_t`. The value zero that `KacMoody.Presented.cellOf` gives outside the spans of diagrams is not taken: the three layers form a diagram from the word `E_s F_t` to the word `F_t E_s`. -/
noncomputable def sigma (s t : I) (mu nu : X) (hw : mu + α s - α t = nu) :
    EF k α Q s t mu nu hw ⟶ FE k α Q s t mu nu hw :=
  Presented.cellOf _ _
    (gen k α mu [] (Gen.unit t) [(1, s), (-1, t)] *
      gen k α mu [(-1, t)] (Gen.cross t s) [(-1, t)] *
      gen k α mu [(-1, t), (1, s)] (Gen.counit t) [])

end KacMoody.A1

namespace KacMoody.A1

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The source of `ρ_{s,μ}`, as a finite family of 1-morphisms of `A₁` from `μ` to `μ`: the
1-morphism `E_s F_s 1_μ` and, if `n = ⟨h_s, μ⟩` is negative, `-n` copies of the identity
`1_μ`. -/
def rhoSource (s : I) (mu : X) : Mat_ ((mk mu : A1 k α Q) ⟶ mk mu) :=
  Mat_.mk (Option (Fin (-h s mu).toNat)) fun
    | none => EF k α Q s s mu mu (add_sub_cancel_right mu (α s))
    | some _ => 𝟙 (mk mu)

/-- The target of `ρ_{s,μ}`, as a finite family of 1-morphisms of `A₁` from `μ` to `μ`: the
1-morphism `F_s E_s 1_μ` and, if `n = ⟨h_s, μ⟩` is positive, `n` copies of the identity
`1_μ`. -/
def rhoTarget (s : I) (mu : X) : Mat_ ((mk mu : A1 k α Q) ⟶ mk mu) :=
  Mat_.mk (Option (Fin (h s mu).toNat)) fun
    | none => FE k α Q s s mu mu (add_sub_cancel_right mu (α s))
    | some _ => 𝟙 (mk mu)

/-- The 2-morphism `ρ_{s,μ}` of Rouquier's 2-category `A₁`, for an index `s` and a weight `μ`
with `n = ⟨h_s, μ⟩`, as the matrix of its components.

If `n ≥ 0` it goes from `E_s F_s 1_μ` to the sum of `F_s E_s 1_μ` and `n` copies of `1_μ`: its
component into `F_s E_s 1_μ` is the crossing `σ_ss`, and its component into the `i`-th copy of
`1_μ`, for `0 ≤ i < n`, is `ε_s ∘ (x_s^i F_s)`, the counit preceded by `i` dots on the strand
`E_s`. If `n ≤ 0` it goes from the sum of `E_s F_s 1_μ` and `-n` copies of `1_μ` to
`F_s E_s 1_μ`: it is `σ_ss` on `E_s F_s 1_μ` and `(F_s x_s^j) ∘ η_s`, the unit followed by `j`
dots on the strand `E_s`, on the `j`-th copy of `1_μ`, for `0 ≤ j < -n`. For `n = 0` both
descriptions give the single component `σ_ss`.

See more: rouquier-2-kac-moody p.34
See more: rouquier-2-kac-moody p.34
Convention: a map between direct sums of 1-morphisms is the matrix of its components, a morphism of Mathlib's additive envelope `CategoryTheory.Mat_` of the category of 1-morphisms from `μ` to `μ`; its source `KacMoody.A1.rhoSource` is `E_s F_s 1_μ` with `max(0, -n)` copies of `1_μ` and its target `KacMoody.A1.rhoTarget` is `F_s E_s 1_μ` with `max(0, n)` copies, so that one definition covers both cases; the pairing `⟨α_s^∨, μ⟩` is `h s μ`, for any family `h` of additive maps from the weights to the integers; the components between two copies of `1_μ`, which occur in neither case, are zero; the other components are classes of diagrams, and the value zero that `KacMoody.Presented.cellOf` gives outside the spans of diagrams is not taken. -/
noncomputable def rho (s : I) (mu : X) : rhoSource k α h Q s mu ⟶ rhoTarget k α h Q s mu :=
  fun a b => match a, b with
    | none, none => sigma k α Q s s mu mu (add_sub_cancel_right mu (α s))
    | none, some i =>
      Presented.cellOf _ _
        (gen k α mu [] (Gen.dot s) [(-1, s)] ^ (i : ℕ) * gen k α mu [] (Gen.counit s) [])
    | some j, none =>
      Presented.cellOf _ _
        (gen k α mu [] (Gen.unit s) [] * gen k α mu [(-1, s)] (Gen.dot s) [] ^ (j : ℕ))
    | some _, some _ => 0

end KacMoody.A1
