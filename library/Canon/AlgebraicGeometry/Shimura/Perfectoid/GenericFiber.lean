import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Etale

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- `Y/a = Y ⊗_O O/a`: the reduction of a scheme `Y` over `Spec O` modulo `a ∈ O`, i.e. the
pullback of `Y → Spec O` along the closed immersion `Spec(O/a) → Spec O`. For a formal scheme
over `ℤ_p^cycl`, apply it to the scheme `Y ⊗ ℤ_p^cycl/pⁿ` for any `n` with `pⁿ ∈ (a)`.
See more: scholze-torsion-locally-symmetric, p. 38, prose.
Catalogue: nt-not-notation-y-a-for-reduction-of-a-formal-scheme-modulo-an-elem. -/
def reductionMod {O : Type u} [CommRing O] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of O)) (a : O) :
    Scheme.{u} :=
  Limits.pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a}))))

/-- `Y[1/m] = Y ×_{Spec ℤ} Spec ℤ[1/m]`: the base change of `Y` along `Spec ℤ[1/m] → Spec ℤ`,
i.e. `Y` restricted to the open subscheme of `Spec ℤ` away from the primes dividing `m`. For
`Y` in universe `u`, `Spec ℤ` and `Spec ℤ[1/m]` are taken with their rings lifted to `u`.
See more: deligne-bourbaki-355, §4, p. 22, prose, unnumbered.
Catalogue: nt-not-notation-y-1-m-for-localised-base-change. -/
def awayBaseChange (Y : Scheme.{u}) (m : ℤ) : Scheme.{u} :=
  Limits.pullback (specULiftZIsTerminal.from Y)
    (Spec.map (CommRingCat.ofHom ((ULift.ringEquiv.symm.toRingHom.comp
      (algebraMap ℤ (Localization.Away m))).comp ULift.ringEquiv.toRingHom)))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-- The comparison morphism `λ_{U/Kp} : (U_η̄/Kp)_ét → U_s̄,ét`, for `U = Spf(A°)` with a
`Kp`-action that is trivial on `U_s = Spec(A°/p)`. It is given by its inverse-image functor
`V ↦ Ṽ` on the affine étale site of `Spec(R/p)`, where `R = A° ⊗̂ O_C` with its `Kp`-action,
`p` is a prime, and `R` is `p`-adically complete.
Here `Ṽ` is the `Kp`-equivariant étale lift to `U_{O_C}` of an étale `V = Spec B → U_s̄`, and
`λ⁻¹V` is its generic fibre `Ṽ_η̄`. The structure records the ring `B̃` of `Ṽ = Spf B̃`, an
`R`-algebra in `Action CommRingCat Kp` that is `p`-adically complete with `R/pⁿ → B̃/pⁿB̃` étale
for every `n` (so `Ṽ → U_{O_C}` is an étale map of `p`-adic formal schemes, determined by `V`),
and the reduction `B̃ → B`. The reduction is onto, has
kernel `pB̃`, lies over `R → R/p`, is natural in `V`, and is `Kp`-invariant. An étale cover
of `V` goes to a jointly surjective family of `Spec B̃ᵢ → Spec B̃`. Only this integral datum is
recorded: the generic fibre `Ṽ_η̄` and the site `(U_η̄/Kp)_ét` are not built.
See more: caraiani-scholze-generic-part, p. 85-86, prose.
Catalogue: nt-con-comparison-morphism-u-kp-between-the-equivariant-generic-fib. -/
structure EquivariantGenericFiberComparison (p : ℕ) [Fact p.Prime] {Kp : Type u} [Group Kp]
    (R : Action CommRingCat.{u} Kp) [IsAdicComplete (Ideal.span {(p : R.V)}) R.V] where
  /-- `Kp` acts trivially on `U_s`: `g x ≡ x mod p` on `R`. -/
  smul_sub_mem_base : ∀ (g : Kp) (x : R.V), (R.ρ g).hom x - x ∈ Ideal.span {(p : R.V)}
  /-- `V ↦ Ṽ`: the `Kp`-equivariant lift, an `R`-algebra with `Kp`-action. -/
  lift : (Spec (.of (R.V ⧸ Ideal.span {(p : R.V)}))).AffineEtale ⥤ (Under R)ᵒᵖ
  /-- `Ṽ = Spf B̃` is a `p`-adic formal scheme: `B̃` is `p`-adically complete. -/
  isAdicComplete : ∀ V,
    IsAdicComplete (Ideal.span {(p : (lift.obj V).unop.right.V)}) (lift.obj V).unop.right.V
  /-- `Ṽ → U_{O_C}` is an étale map of formal schemes: `R/pⁿ → B̃/pⁿB̃` is étale for every `n`. -/
  etale_quotientMap : ∀ V (n : ℕ),
    (Ideal.quotientMap (Ideal.span {(p : (lift.obj V).unop.right.V)} ^ n)
      (lift.obj V).unop.hom.hom.hom (I := Ideal.span {(p : R.V)} ^ n)
      (Ideal.map_le_iff_le_comap.mp (by
        rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]))).Etale
  /-- The reduction `B̃ → B = 𝒪(V)`: `Ṽ ×_{U_{O_C}} U_s̄ ≅ V`. -/
  red : ∀ V, (lift.obj V).unop.right.V →+* (unop V.toComma.left : CommRingCat.{u})
  red_surjective : ∀ V, Function.Surjective (red V)
  ker_red : ∀ V, RingHom.ker (red V) = Ideal.span {(p : (lift.obj V).unop.right.V)}
  /-- The reduction lies over `R → R/p`: `Spec B → Spec(R/p) → Spec R` is `Spec B → Ṽ → Spec R`. -/
  red_over : ∀ V, V.toComma.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) =
    Spec.map (CommRingCat.ofHom ((red V).comp (lift.obj V).unop.hom.hom.hom))
  /-- The reduction is natural: the lift of `f : V → W` reduces to `f`. -/
  red_map : ∀ {V W} (f : V ⟶ W) (x : (lift.obj W).unop.right.V),
    red V ((lift.map f).unop.right.hom.hom x) = f.toCommaMorphism.left.unop.hom (red W x)
  /-- `V ↦ Ṽ` takes covers to covers: if the `Spec Bᵢ → Spec B` of a family `Vᵢ → V` are jointly
  surjective, so are the `Spec B̃ᵢ → Spec B̃`. -/
  lift_cover : ∀ {ι : Type u} {V : (Spec (.of (R.V ⧸ Ideal.span {(p : R.V)}))).AffineEtale}
    (W : ι → (Spec (.of (R.V ⧸ Ideal.span {(p : R.V)}))).AffineEtale) (f : ∀ i, W i ⟶ V),
    (∀ x : PrimeSpectrum (unop V.toComma.left : CommRingCat.{u}),
      ∃ i y, PrimeSpectrum.comap (f i).toCommaMorphism.left.unop.hom y = x) →
    ∀ x : PrimeSpectrum (lift.obj V).unop.right.V,
      ∃ i y, PrimeSpectrum.comap (lift.map (f i)).unop.right.hom.hom y = x
  /-- `Kp` acts trivially on the special fibre of `Ṽ`: `g x ≡ x mod p` on `B̃`. -/
  smul_sub_mem : ∀ V (g : Kp) (x : (lift.obj V).unop.right.V),
    ((lift.obj V).unop.right.ρ g).hom x - x ∈ Ideal.span {(p : (lift.obj V).unop.right.V)}

end AlgebraicGeometry
