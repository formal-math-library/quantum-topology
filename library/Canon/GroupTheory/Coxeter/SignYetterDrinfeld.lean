import Canon.GroupTheory.Coxeter.Basic
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld

open Finsupp

namespace CoxeterSystem

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The reflections `T = {g s g⁻¹ | g ∈ W, s ∈ S}` of a Coxeter system, as a subset of `W` that
is stable under conjugation (`toConjAct g • t = g t g⁻¹`). Its elements are those of
`cs.reflections`, and its carrier type is `{t : W // cs.IsReflection t}` up to unfolding.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, Definition 3.11, p. 29.
Catalogue: rt-def-set-reflections-coxeter-group. -/
def reflectionsSubMulAction : SubMulAction (ConjAct W) W where
  carrier := {t | cs.IsReflection t}
  smul_mem' g t ht := by
    rw [ConjAct.smul_def]
    exact ht.conj _

/-- The conjugation-stable subset of reflections is the standing set `cs.reflections`.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, Definition 3.11, p. 29.
Catalogue: rt-def-set-reflections-coxeter-group. -/
theorem coe_reflectionsSubMulAction :
    (cs.reflectionsSubMulAction : Set W) = cs.reflections :=
  rfl

/-- The sign cocycle `φ(g, t) = (-1)^{ℓ(g)}` (3.16) on the reflections, as a
`ConjugationCocycle`: its fields are (3.12) `φ(1, t) = 1` and (3.13)
`φ(gh, t) = φ(g, hth⁻¹) φ(h, t)`. Its values are those of the standing `cs.signCocycle k`.
Regime: the source assumes a ground field `k`, with `φ` valued in `k \ {0}`; here `k` is any
commutative ring, the zero ring included, with values in its units `kˣ`; recovered by taking `k`
a field, where `kˣ = k \ {0}`.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, Definition 3.11, eq. (3.16), p. 29.
Catalogue: rt-def-sign-cocycle-yetter-drinfeld-module-coxeter-group. -/
def signConjugationCocycle (k : Type*) [CommRing k] :
    ConjugationCocycle k cs.reflectionsSubMulAction where
  toFun g t := cs.signCocycle k g ⟨t, t.2⟩
  map_one t := by simp only [signCocycle, map_one]
  map_mul g h t := by simp only [signCocycle, map_mul]

/-- The values of the sign `ConjugationCocycle` are those of the standing `cs.signCocycle k`.
Regime: the source assumes a ground field `k`; here `k` is any commutative ring, the zero ring
included; recovered by taking `k` a field.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, Definition 3.11, eq. (3.16), p. 29.
Catalogue: rt-def-sign-cocycle-yetter-drinfeld-module-coxeter-group. -/
theorem signConjugationCocycle_toFun (k : Type*) [CommRing k] (g : W)
    (t : {t : W // cs.IsReflection t}) :
    (cs.signConjugationCocycle k).toFun g ⟨t, t.2⟩ = cs.signCocycle k g t :=
  rfl

/-- The Yetter–Drinfeld module `V(W, T, φ)` over `W` for the sign cocycle `φ(g, t) = (-1)^{ℓ(g)}`:
the general `V(Γ, T, φ)` (`ConjugationCocycle.yetterDrinfeld`) for `Γ = W`, `T` the reflections
and `φ` the sign cocycle. It is the free module on the reflections `x_t`, with action
`g · x_t = φ(g, t) x_{g t g⁻¹}` (3.14) and coaction `δ(x_t) = t ⊗ x_t` (3.15).
Regime: the source assumes a ground field `k`, with `φ` valued in `k \ {0}`; here `k` is any
commutative ring, the zero ring included, with `φ` valued in `kˣ`; recovered by taking `k` a
field.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, §3.4, eq. (3.14)-(3.15), p. 29.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, Definition 3.11, p. 29.
Catalogue: rt-def-sign-cocycle-yetter-drinfeld-module-coxeter-group. -/
noncomputable def signYetterDrinfeldModule (k : Type*) [CommRing k] :
    YetterDrinfeldRepresentation k W ({t : W // cs.IsReflection t} →₀ k) :=
  (cs.signConjugationCocycle k).yetterDrinfeld

/-- `V(W, T, φ)` is the general `V(Γ, T, φ)` of the sign cocycle on the reflections.
Regime: the source assumes a ground field `k`; here `k` is any commutative ring, the zero ring
included; recovered by taking `k` a field.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, Definition 3.11, p. 29.
Catalogue: rt-def-sign-cocycle-yetter-drinfeld-module-coxeter-group. -/
theorem signYetterDrinfeldModule_eq_yetterDrinfeld (k : Type*) [CommRing k] :
    cs.signYetterDrinfeldModule k = (cs.signConjugationCocycle k).yetterDrinfeld :=
  rfl

/-- The action of `V(W, T, φ)` is the standing action `cs.signYetterDrinfeld k` (3.14).
Regime: the source assumes a ground field `k`; here `k` is any commutative ring, the zero ring
included; recovered by taking `k` a field.
See more: Andruskiewitsch–Schneider, *Pointed Hopf algebras*, §3.4, eq. (3.14), p. 29.
Catalogue: rt-def-sign-cocycle-yetter-drinfeld-module-coxeter-group. -/
theorem signYetterDrinfeldModule_ρ_eq (k : Type*) [CommRing k] :
    (cs.signYetterDrinfeldModule k).ρ = cs.signYetterDrinfeld k :=
  rfl

end CoxeterSystem
