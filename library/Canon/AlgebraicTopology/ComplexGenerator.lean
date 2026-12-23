/-
The generators of the cohomology of complex vector spaces relative to the complement of the
origin determined by the complex orientation.
-/
import Canon.AlgebraicTopology.EuclideanGenerator
import Mathlib.Analysis.Complex.Basic

/-!
# The complex orientation class of `ℂ^n`

The complex plane carries the orientation of the real basis `1`, `i`, which gives a generator `ω`
of `H^2(ℂ, ℂ ∖ 0; ℤ)`; its `n`-fold cross product is the generator of `H^{2n}(ℂ^n, ℂ^n ∖ 0; ℤ)`
of the complex orientation.  Classes of even degree commute, so no sign convention of the cross
product enters.

## Main definitions

* `AlgebraicTopology.relativeCohomology.complexLineGenerator`: the class `ω`.
* `AlgebraicTopology.relativeCohomology.complexGenerator`: the class of `ℂ^n`.
-/

namespace AlgebraicTopology

/-- The real coordinates `z ↦ (re z, im z)` of the complex plane. -/
def complexReImMap : C(ℂ, ℝ × ℝ) :=
  ⟨fun z => (z.re, z.im), Complex.continuous_re.prodMk Complex.continuous_im⟩

/-- A non-zero complex number has a non-zero real or imaginary part. -/
theorem mapsTo_complexReImMap :
    Set.MapsTo complexReImMap ({0}ᶜ : Set ℂ)
      (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := by
  intro z hz
  by_contra h
  rw [Set.mem_union, not_or] at h
  exact hz (Complex.ext (not_not.1 h.1) (not_not.1 h.2))

/-- The map `ℂ^(n+1) → ℂ^n × ℂ` that splits off the last coordinate. -/
def complexSplitLast (n : ℕ) : C(Fin (n + 1) → ℂ, (Fin n → ℂ) × ℂ) :=
  ⟨fun z => (fun i => z i.castSucc, z (Fin.last n)),
    (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last n))⟩

/-- Splitting off the last coordinate maps a vector other than zero to a pair with a component
other than zero. -/
theorem mapsTo_complexSplitLast (n : ℕ) :
    Set.MapsTo (complexSplitLast n) ({0}ᶜ : Set (Fin (n + 1) → ℂ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) := by
  intro z hz
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h1 : (fun i : Fin n => z i.castSucc) = 0 := not_not.1 h.1
  have h2 : z (Fin.last n) = 0 := not_not.1 h.2
  exact hz (funext fun i => Fin.lastCases h2 (fun j => congrFun h1 j) i)

/-- In the one-point space `ℂ^0` the complement of the origin is empty. -/
theorem complexCompl_zero_eq_empty : ({0}ᶜ : Set (Fin 0 → ℂ)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun z hz => hz (Subsingleton.elim z 0)

namespace relativeCohomology

/-- The generator `ω` of `H^2(ℂ, ℂ ∖ 0; ℤ)` of the complex orientation: the pull-back along
`z ↦ (re z, im z)` of the cross product `e × e`, without sign, of two copies of the class `e` of
`H^1(ℝ, ℝ ∖ 0; ℤ)`.  It takes the value `1` on a square around the origin that runs
counterclockwise. -/
noncomputable def complexLineGenerator : relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2 :=
  map ℤ ℤ 2 complexReImMap mapsTo_complexReImMap
    (crossProduct ℤ (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
      (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
      (lineGenerator ℤ) (lineGenerator ℤ))

/-- The generator of `H^{2n}(ℂ^n, ℂ^n ∖ 0; ℤ)` determined by the complex orientation of `ℂ^n`:
the `n`-fold cross product of the generator `ω` of `H^2(ℂ, ℂ ∖ 0; ℤ)` that takes the value `1` on
a square around the origin run counterclockwise.  For `n = 0` it is the unit class of the point.

See more: standard textbooks
Convention: the preferred orientation of a complex vector space, that of the real basis `z₁, i z₁, …, zₙ, i zₙ`; `ω` is `+1` on its fundamental class, cochains evaluated without sign; `ℂ^n` is `Fin n → ℂ`; the factors have even degree, so the sign of their cross product does not enter. -/
noncomputable def complexGenerator :
    (n : ℕ) → relativeCohomology ℤ (Fin n → ℂ) ℤ ({0}ᶜ : Set (Fin n → ℂ)) (2 * n)
  | 0 => relativeCohomology.unitClass ℤ complexCompl_zero_eq_empty
  | n + 1 => map ℤ ℤ (2 * (n + 1)) (complexSplitLast n) (mapsTo_complexSplitLast n)
      (crossProduct ℤ (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
        (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
        (complexGenerator n) complexLineGenerator)

end relativeCohomology

end AlgebraicTopology
