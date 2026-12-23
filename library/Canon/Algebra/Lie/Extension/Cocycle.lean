import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Loop
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option maxSynthPendingDepth 3

open LieModule.Cohomology TensorProduct

namespace LieModule.Cohomology

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- The *two-coboundaries* of `L` with coefficients in `M`: the two-cocycles of the form `d₁₂ f`
for a one-cochain `f : L →ₗ[R] M`. With trivial coefficients `d₁₂ f (x, y) = -f [x, y]`, so these
are the source's coboundaries `c(x, y) = f([x, y])` (replace `f` by `-f`).

See more: Frenkel, *Langlands correspondence for loop groups*, §A.4, prose, p. 384.
Catalogue: rt-def-second-lie-algebra-cohomology-group. -/
def twoCoboundary : Submodule R (twoCocycle R L M) :=
  (LinearMap.range (d₁₂ R L M)).comap (twoCocycle R L M).subtype

/-- The *second Lie algebra cohomology* `H²(L, M)`: two-cocycles modulo two-coboundaries. The
source's `H²(𝔤, ℂ)` is `H2 ℂ 𝔤 (TrivialLieModule ℂ 𝔤 ℂ)`.

See more: Frenkel, *Langlands correspondence for loop groups*, §A.4, prose, p. 384.
Catalogue: rt-def-second-lie-algebra-cohomology-group. -/
abbrev H2 : Type _ :=
  twoCocycle R L M ⧸ twoCoboundary R L M

variable {R L M} in
/-- A two-cocycle is a coboundary iff it is `d₁₂ f` for some one-cochain `f`.

See more: Frenkel, *Langlands correspondence for loop groups*, §A.4, prose, p. 384.
Catalogue: rt-def-second-lie-algebra-cohomology-group. -/
@[simp]
lemma mem_twoCoboundary_iff (c : twoCocycle R L M) :
    c ∈ twoCoboundary R L M ↔ ∃ f, d₁₂ R L M f = c :=
  Iff.rfl

end LieModule.Cohomology

namespace LieAlgebra.Extension

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
  [IsLieAbelian M]

/-- The *Chevalley–Eilenberg two-cocycle of a split extension* `0 → M → E → L → 0` with `M`
abelian: for a linear section `s` of the projection, `ψ(a, b) = s [a, b] - [s a, s b]`, with values
in `M` carrying the `L`-module structure induced by the extension. This is the source's sign, the
negative of Mathlib's `twoCocycleOf`; changing `s` changes `ψ` by a coboundary.

See more: Frenkel, *Langlands correspondence for loop groups*, §5.5, p. 147, prose.
Catalogue: rt-con-chevalley-eilenberg-2-cocycle-lie-algebra-extension. -/
noncomputable def splittingCocycle (E : Extension R M L) {s : L →ₗ[R] E.L}
    (hs : Function.LeftInverse E.proj s) :
    letI := E.ringModuleOf
    have := E.lieModuleOf
    twoCocycle R L M :=
  letI := E.ringModuleOf
  have := E.lieModuleOf; -E.twoCocycleOf hs

/-- The source's cocycle of a split extension is the negative of Mathlib's `twoCocycleOf`.

See more: Frenkel, *Langlands correspondence for loop groups*, §5.5, p. 147, prose.
Catalogue: rt-con-chevalley-eilenberg-2-cocycle-lie-algebra-extension. -/
lemma splittingCocycle_eq_neg (E : Extension R M L) {s : L →ₗ[R] E.L}
    (hs : Function.LeftInverse E.proj s) :
    letI := E.ringModuleOf
    have := E.lieModuleOf
    E.splittingCocycle hs = -E.twoCocycleOf hs :=
  rfl

end LieAlgebra.Extension

namespace LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] [IsAddTorsionFree R]

namespace Heisenberg

/-- The symmetric bilinear form `⟨u, v⟩ = u₀ v₀ - u₁ v₁` on `R² = R p ⊕ R q` (`p = e₀`,
`q = e₁`): `⟨p, p⟩ = 1`, `⟨q, q⟩ = -1`, `⟨p, q⟩ = 0`. The two signs are those of the source's
relations, which differ on the two blocks: the bracket relations for the `p` generators and
for the `q` generators carry opposite signs (the source prints the central element in bold).

See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, displayed
relations.
Catalogue: rt-def-heisenberg-lie-algebra. -/
def form : LinearMap.BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun u v => u 0 * v 0 - u 1 * v 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The Heisenberg two-cocycle on the loop algebra `R[t, t⁻¹] ⊗ R²` with trivial coefficients
`R`: `c(tⁿ ⊗ u, tᵐ ⊗ v) = n δ_{n+m,0} ⟨u, v⟩`, i.e. `-Res_{t=0} ⟨f, dg⟩`. Here `⟨u, v⟩` is the
form `u₀ v₀ - u₁ v₁` (`Heisenberg.form`) on the abelian Lie algebra `R²` spanned by `p = e₀`
and `q = e₁` (abelian: the commutator bracket of the commutative ring `Fin 2 → R`). The signs
follow the source's displayed relations.

See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, displayed
relations.
Catalogue: rt-def-heisenberg-lie-algebra. -/
noncomputable def cocycle :
    twoCocycle R (loopAlgebra R ℤ (Fin 2 → R))
      (TrivialLieModule R (loopAlgebra R ℤ (Fin 2 → R)) R) :=
  -LoopAlgebra.twoCocycleOfBilinear R ℤ (Fin 2 → R) (form R)
    (@id (LinearMap.BilinForm.lieInvariant (Fin 2 → R) (form R)) fun x y z => by
      have h : ∀ a b : Fin 2 → R, ⁅a, b⁆ = 0 := fun a b => by rw [Ring.lie_def, mul_comm, sub_self]
      simp only [h, map_zero, LinearMap.zero_apply, neg_zero])
    (LinearMap.BilinForm.isSymm_def.mpr fun u v => by
      show u 0 * v 0 - u 1 * v 1 = v 0 * u 0 - v 1 * u 1
      ring)

end Heisenberg

/-- The *Heisenberg Lie algebra* with generators `p_n, q_n` (`n ∈ ℤ`) and central element `1`:
the central extension (`ofTwoCocycle`) of the loop algebra `R[t, t⁻¹] ⊗ R²` by `R` along
`Heisenberg.cocycle`, so `[p_n, p_m] = n δ_{n,-m} 1`, `[q_n, q_m] = -n δ_{n,-m} 1` and
`[p_n, q_m] = 0`, matching the source's displayed relations.
Over a general commutative ring `R` without additive torsion (the source has `R = ℂ`).

See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose and
displayed relations.
Catalogue: rt-def-heisenberg-lie-algebra. -/
abbrev Heisenberg : Type _ :=
  ofTwoCocycle (Heisenberg.cocycle R)

namespace Heisenberg

/-- The generator `p_n = tⁿ ⊗ p` of the Heisenberg Lie algebra.

See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-def-heisenberg-lie-algebra. -/
noncomputable def p (n : ℤ) : Heisenberg R :=
  ofProd (cocycle R) (AddMonoidAlgebra.single n 1 ⊗ₜ Pi.single 0 1, 0)

/-- The generator `q_n = tⁿ ⊗ q` of the Heisenberg Lie algebra.

See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-def-heisenberg-lie-algebra. -/
noncomputable def q (n : ℤ) : Heisenberg R :=
  ofProd (cocycle R) (AddMonoidAlgebra.single n 1 ⊗ₜ Pi.single 1 1, 0)

/-- The central element `1` of the Heisenberg Lie algebra.

See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-def-heisenberg-lie-algebra. -/
noncomputable def central : Heisenberg R :=
  ofProd (cocycle R) (0, (TrivialLieModule.equiv R (loopAlgebra R ℤ (Fin 2 → R)) R).symm 1)

end Heisenberg

end LieAlgebra
