import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Subfunctor.Basic

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

namespace AffineScheme

/-- The formal completion `Y^∧_{Y'}` of a prestack `Y` along `f : Y' → Y`: the sub-prestack of `Y`
whose `S`-points are the `y ∈ Y(S)` such that for every reduced affine scheme `T` and map
`g : T → S` the restriction `g^* y ∈ Y(T)` lies in the image of `Y'(T)`. For `f` a monomorphism
(in particular a closed embedding, the source's case) this is
`Maps(S, Y) ×_{Maps(S_red, Y)} Maps(S_red, Y')`, since every reduced `T → S` factors through
`S_red`. The tautological map `Y^∧_{Y'} → Y` is `(formalCompletion f).ι`.
Not claimed: for `f` not a monomorphism it gives only the image in `Y` of that fibre product
(`mem_formalCompletion_iff_reduction` in the tests) and differs from the fibre product itself
(along `{0, 1} → pt` it equals `pt`: `formalCompletion_twoPoints`). The source's standing
hypotheses (`Y` 1-affine, `f` a closed embedding) are not imposed. Prestacks are `Type`-valued on classical affine
schemes, so `ᶜˡS = S` and only the classical, 0-truncated part of the source's prestack is
defined. The comparison with the fibre product at `S = Spec R` is proved in the test file
(`mem_formalCompletion_iff_existsUnique`), not in this module.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §4.1.2, unnumbered.
Catalogue: rt-def-formal-completion-3. -/
def formalCompletion {Y' Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) : Subfunctor Y where
  obj S := {y | ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S.unop), IsReduced T.obj →
    Y.map g.op y ∈ Set.range (f.app (op T))}
  map {S S'} i y hy T g hT := by
    have := hy (g ≫ i.unop) hT
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this

end AffineScheme

namespace FormalAffineScheme

variable {R : Type u} [CommRing R] {m : ℕ}

/-- The ideal `(f₁ⁿ, …, fₘⁿ)` of `R` cutting out the `n`-th stage `Yₙ = Spec Rₙ` of the exhaustion
of the formal affine scheme presented by `f : Fin m → R` (classically,
`Rₙ = R ⊗_{e[t₁,…,tₘ]} e[t₁,…,tₘ]/(t₁ⁿ,…,tₘⁿ)` with `tᵢ ↦ fᵢ` is `R ⧸ (f₁ⁿ, …, fₘⁿ)`).
Not claimed: the source's `Rₙ` is a derived tensor product of connective commutative
`e`-algebras; this ideal gives only its classical truncation `R ⧸ (f₁ⁿ, …, fₘⁿ)`, and `R` is any
commutative ring, with no ground field `e`. The source has `n ≥ 1`; `n = 0` is admitted, as the
formula gives it.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, §7.1.1.
Catalogue: rt-not-standard-notation-exhaustion-formal-affine-scheme. -/
def exhaustionIdeal (f : Fin m → R) (n : ℕ) : Ideal R :=
  Ideal.span (Set.range fun i => f i ^ n)

/-- The exhaustion of the formal affine scheme presented by `f : Fin m → R`: the functor
`ℕ ⥤ Over (Spec R)` sending `n` to `Yₙ = Spec (R ⧸ (f₁ⁿ, …, fₘⁿ))` with its closed embedding
`iₙ : Yₙ → Spec R`, and `n₁ ≤ n₂` to the closed embedding `i_{n₁,n₂} : Yₙ₁ → Yₙ₂` over `Spec R`.
Not claimed: `Yₙ` is the classical truncation of the source's derived scheme `Spec Rₙ`, over any
commutative ring `R`. The source has `n ≥ 1`; `n = 0` is admitted, with `Y₀ = ∅` if `m > 0` and
`Y₀ = Spec R` if `m = 0`. The formal affine scheme `colim Yₙ`
and `i∞ : Y → Spec R` are not declared here (they are `FormalAffineScheme.overSpec` of
`Canon.AlgebraicGeometry.IndScheme.Formal`), and `R = Γ(Y, O_Y)` (Remark 7.1.2) is not claimed.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, §7.1.1.
Catalogue: rt-not-standard-notation-exhaustion-formal-affine-scheme. -/
noncomputable def exhaustion (f : Fin m → R) : ℕ ⥤ Over (Spec (CommRingCat.of R)) where
  obj n := Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (exhaustionIdeal f n))))
  map {n₁ n₂} h :=
    have hle : exhaustionIdeal f n₂ ≤ exhaustionIdeal f n₁ := by
      have hn := h.le
      refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
      exact Ideal.mem_of_dvd _ (pow_dvd_pow _ (by omega)) (Ideal.subset_span ⟨i, rfl⟩)
    Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hle))) (by
    dsimp
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk])
  map_id n := by
    apply Over.OverMorphism.ext
    simp only [Over.homMk_left, Over.id_left]
    refine (congrArg Spec.map ?_).trans (Spec.map_id _)
    ext x
    rfl
  map_comp {n₁ n₂ n₃} h h' := by
    apply Over.OverMorphism.ext
    simp only [Over.homMk_left, Over.comp_left]
    rw [← Spec.map_comp]
    congr 1
    ext x
    rfl

/-- The open complement `U ⊆ Spec R` of `Y₁ = Spec (R ⧸ (f₁, …, fₘ))` for the formal affine scheme
presented by `f : Fin m → R`: the union of the basic opens `D(fᵢ)`.
Not claimed: only the open subset is declared; the scheme `U` and the open embedding
`j : U → Spec R` are Mathlib's `(openComplement f).toScheme` and `(openComplement f).ι`. `R` is
any commutative ring: the source's derived structure and ground field `e` are absent. For
`m = 0` it is empty.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, §7.1.1.
Catalogue: rt-not-standard-notation-exhaustion-formal-affine-scheme. -/
noncomputable def openComplement (f : Fin m → R) : (Spec (CommRingCat.of R)).Opens :=
  ⨆ i, PrimeSpectrum.basicOpen (f i)

end FormalAffineScheme

end AlgebraicGeometry
