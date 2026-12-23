import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# A compact manifold is determined by its embedded image

Two compact manifolds, with or without boundary, that are embedded in `ℝ^∞ × ℝ^d` with the same
image, each through some `ℝ^r × ℝ^d`, are diffeomorphic, by a diffeomorphism that commutes with
the embeddings.

## Main results

* `HigherBord.eq_padProd_of_toInf_eq`: two points of `ℝ^r × ℝ^d` and `ℝ^r' × ℝ^d` with the same
  image in `ℝ^∞ × ℝ^d` differ by filling up with zeros, or cutting off zeros.
* `HigherBord.exists_diffeomorph_of_range_toInf_eq`: the diffeomorphism.
-/

open Set Function
open scoped Manifold ContDiff

namespace HigherBord

/-- If a point of `ℝ^r' × ℝ^d` and a point of `ℝ^r × ℝ^d` have the same image in `ℝ^∞ × ℝ^d`,
then the first is the second with its first factor filled up with zeros, or cut off. -/
theorem eq_padProd_of_toInf_eq {r r' d : ℕ} {u : (Fin r → ℝ) × (Fin d → ℝ)}
    {u' : (Fin r' → ℝ) × (Fin d → ℝ)} {s : ExtSimplex 0}
    (h : Total.toInf (u'.1, u'.2, s) = Total.toInf (u.1, u.2, s)) : u' = padProd r r' d u := by
  have h1 : extendZero r' u'.1 = extendZero r u.1 := congrArg Prod.fst h
  have h2 : u'.2 = u.2 := congrArg (fun x : TotalInf d 0 => x.2.1) h
  refine Prod.ext (funext fun i => ?_) h2
  have h3 := congrFun h1 i
  have hi : (i : ℕ) < r' := i.2
  by_cases hr : (i : ℕ) < r
  · simpa [extendZero, padProd, padCLM, hi, hr] using h3
  · simpa [extendZero, padProd, padCLM, hi, hr] using h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [CompactSpace M']

/-- Two compact manifolds, with or without boundary, that are embedded in `ℝ^∞ × ℝ^d` with the
same image, by smooth injective maps with injective differentials to `ℝ^r × ℝ^d` and to
`ℝ^r' × ℝ^d` followed by the inclusions, are diffeomorphic, by a diffeomorphism that commutes
with the embeddings. -/
theorem exists_diffeomorph_of_range_toInf_eq {r r' d : ℕ} (s : ExtSimplex 0)
    {j : M → (Fin r → ℝ) × (Fin d → ℝ)} {j' : M' → (Fin r' → ℝ) × (Fin d → ℝ)}
    (hj : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) ∞ j) (hinj : Injective j)
    (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) j x))
    (hj' : ContMDiff I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin d → ℝ)) ∞ j') (hinj' : Injective j')
    (hd' : ∀ x, Injective (mfderiv I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin d → ℝ)) j' x))
    (hrange : range (fun x => Total.toInf ((j x).1, (j x).2, s)) =
      range (fun x => Total.toInf ((j' x).1, (j' x).2, s))) :
    ∃ e : M ≃ₘ^∞⟮I, I'⟯ M', ∀ x,
      Total.toInf ((j' (e x)).1, (j' (e x)).2, s) = Total.toInf ((j x).1, (j x).2, s) := by
  have hex : ∀ x, ∃ y, Total.toInf ((j' y).1, (j' y).2, s) = Total.toInf ((j x).1, (j x).2, s) :=
    fun x => by
      have hx : Total.toInf ((j x).1, (j x).2, s) ∈
          range (fun y => Total.toInf ((j' y).1, (j' y).2, s)) := hrange ▸ mem_range_self x
      exact hx
  have hex' : ∀ y, ∃ x, Total.toInf ((j x).1, (j x).2, s) = Total.toInf ((j' y).1, (j' y).2, s) :=
    fun y => by
      have hy : Total.toInf ((j' y).1, (j' y).2, s) ∈
          range (fun x => Total.toInf ((j x).1, (j x).2, s)) := hrange.symm ▸ mem_range_self y
      exact hy
  choose Φ hΦ using hex
  choose Ψ hΨ using hex'
  have key : ∀ {x x' : M},
      Total.toInf ((j x).1, (j x).2, s) = Total.toInf ((j x').1, (j x').2, s) → x = x' :=
    fun {x x'} h =>
      hinj (Prod.ext (congrArg (fun t : Total r d 0 => t.1) (Total.toInf_injective h))
        (congrArg (fun t : Total r d 0 => t.2.1) (Total.toInf_injective h)))
  have key' : ∀ {y y' : M'},
      Total.toInf ((j' y).1, (j' y).2, s) = Total.toInf ((j' y').1, (j' y').2, s) → y = y' :=
    fun {y y'} h =>
      hinj' (Prod.ext (congrArg (fun t : Total r' d 0 => t.1) (Total.toInf_injective h))
        (congrArg (fun t : Total r' d 0 => t.2.1) (Total.toInf_injective h)))
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x => key ((hΨ (Φ x)).trans (hΦ x))
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => key' ((hΦ (Ψ y)).trans (hΨ y))
  have hΦs : ContMDiff I I' ∞ Φ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hj' hinj' hd'
      ((padProd r r' d).contMDiff.comp hj) fun x => eq_padProd_of_toInf_eq (hΦ x)
  have hΨs : ContMDiff I' I ∞ Ψ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hj hinj hd
      ((padProd r' r d).contMDiff.comp hj') fun y => eq_padProd_of_toInf_eq (hΨ y)
  exact ⟨⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, hΦs, hΨs⟩, hΦ⟩

end HigherBord
