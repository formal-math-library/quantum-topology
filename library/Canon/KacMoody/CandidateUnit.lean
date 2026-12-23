/-
The candidate unit `η̂_{s,λ}` of Rouquier's 2-Kac–Moody algebra.
-/
import Canon.KacMoody.TwoCategory

/-!
# The candidate unit `η̂_{s,λ}` of the 2-Kac–Moody algebra

In Rouquier's 2-Kac–Moody algebra `KacMoody.A` the 1-morphism `F_s` is right dual to `E_s`, with
unit `η_s : 1 → F_s E_s` and counit `ε_s : E_s F_s → 1`. To show that `F_s` is also left dual to
`E_s`, Rouquier introduces for every index `s` and every weight `λ` a 2-morphism
`η̂_{s,λ} : 1_λ → E_s F_s 1_λ`, the candidate for the unit of the second duality. It is defined
through the inverse of the map `ρ_{s,λ}`, by two cases on the sign of `n = ⟨α_s^∨, λ⟩`. This
file defines it as a 2-morphism of `KacMoody.A`, `KacMoody.A.candidateUnit`.

In `KacMoody.A` the inverse of `ρ_{s,λ}` is given by its entries, which are generators: `ψ` from
`F_s E_s 1_λ` to `E_s F_s 1_λ`, and `φ_i` from the `i`-th copy of `1_λ` to `E_s F_s 1_λ` for
`0 ≤ i < n`.
-/

universe u v w

open CategoryTheory PresentedBicategory

namespace KacMoody.A

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The candidate unit `η̂_{s,λ} : 1_λ → E_s F_s 1_λ` of Rouquier's 2-Kac–Moody algebra `A`, for
an index `s` and a weight `λ` with `n = ⟨α_s^∨, λ⟩`.

If `n > 0`, the map `ρ_{s,λ}` from `E_s F_s 1_λ` to the sum of `F_s E_s 1_λ` and `n` copies of
`1_λ` is invertible in `A`, and `η̂_{s,λ}` is the 2-morphism that `ρ_{s,λ}` carries to the tuple
with the entry `(-1)^{n+1}` in the last copy of `1_λ` and zero elsewhere: it is `(-1)^{n+1}`
times the entry `φ_{n-1}` of the inverse of `ρ_{s,λ}` on the last copy of `1_λ`.

If `n ≤ 0`, composition with `σ_ss` is a bijection from the 2-morphisms `1_λ → E_s F_s 1_λ` to
the 2-morphisms `1_λ → F_s E_s 1_λ` modulo the sum `N` of the subspaces
`((F_s x_s^i) ∘ η_s) · End(1_λ)` for `0 ≤ i < -n`, and `η̂_{s,λ}` is the 2-morphism that it
carries to the class of `(-1)^n (F_s x_s^{-n}) ∘ η_s`: the inverse bijection is composition with
the entry `ψ` of the inverse of `ρ_{s,λ}`, so `η̂_{s,λ} = (-1)^n ψ ∘ (F_s x_s^{-n}) ∘ η_s`, the
unit `η_s` followed by `-n` dots on the strand `E_s` and then by `ψ`.

See more: rouquier-2-kac-moody p.35
See more: rouquier-2-kac-moody p.35
Convention: the pairing `⟨α_s^∨, λ⟩` is `h s λ`, for any family `h` of additive maps from the weights to the integers; the inverse of `ρ_{s,λ}` is given in `KacMoody.A` by its entries, the generators `ψ` and `φ_i`, so the 2-morphism determined by its image under `ρ_{s,λ}`, or by the class of its image under `σ_ss`, is written with them; the sign `(-1)^n` for `n ≤ 0` is `(-1)^{-n}`. Both cases are classes of diagrams, and the value zero that `KacMoody.Presented.cellOf` gives outside the spans of diagrams is not taken. -/
noncomputable def candidateUnit (s : I) (lam : X) :
    𝟙 (obj k α h Q lam) ⟶
      F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)) :=
  Presented.cellOf _ _
    (if hn : 0 < h s lam then
      (-1 : k) ^ ((h s lam).toNat + 1) • phi k h lam s ⟨(h s lam).toNat - 1, by omega⟩
    else
      (-1 : k) ^ (-h s lam).toNat •
        (gen k α lam [] (Gen.unit s) [] *
          gen k α lam [(-1, s)] (Gen.dot s) [] ^ (-h s lam).toNat * psi k h lam s s))

end KacMoody.A
