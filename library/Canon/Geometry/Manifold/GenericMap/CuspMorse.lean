import Canon.Geometry.Manifold.GenericMap.Cerf

/-!
# The Cusp and 2D Morse strata of maps into `ℝ² × I`

Among the strata of the refined Thom–Boardman stratification of the jets of maps of a
3-manifold `Σ × I` to `ℝ² × I` (`Manifold.JetSpace.strata3D`; in coordinates
`Manifold.JetSpace.strataInCoordinates`) there are two of codimension two,
the strata of the paths of the two singularities of maps of a surface to the plane: the stratum
`S[001],[01],0` of the Cusp singularities and the stratum `S[011],0` of the 2D Morse
singularities.

## Main definitions

* `Manifold.JetSpace.cuspMorseStratum`: the two strata, as sets of `4`-jets.
-/

open Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

namespace JetSpace

/-- The strata of the **Cusp** and of the **2D Morse** singularities of maps `M → ℝ² × I`, as
sets of `4`-jets. The target `ℝ² × I` is `Fin 3 → ℝ`; the projection `p : ℝ² × I → ℝ × I` keeps
the last two coordinates and `p² : ℝ² × I → I` the last one. For a jet `σ` write `L = coker dσ`.

* `cuspMorseStratum false` is the Cusp stratum `S[001],[01],0`. Its jets have first-order type
  `[001]`: `d(p²σ)` and `d(pσ)` are onto and `dσ` has corank one. With
  `K₁ = ker dσ ⊆ K₂ = ker d(p²σ)`, the second derivative `K₂ → Hom(K₁, L)` has corank `0` and
  its restriction `K₁ → Hom(K₁, L)` has corank `1` (the type `[01]`), and the intrinsic third
  derivative does not vanish on `K₁` (the last `0`: the Thom–Boardman symbol is `(1, 1, 0)`).
* `cuspMorseStratum true` is the 2D Morse stratum `S[011],0`. Its jets have first-order type
  `[011]`: `d(p²σ)` is onto and `d(pσ)`, `dσ` have corank one. With
  `K₁ = ker dσ ⊆ K₂ = ker d(pσ)`, the three second derivatives `K₂ → Hom(K₂, L)`,
  `K₂ → Hom(K₁, L)` and `K₁ → Hom(K₁, L)` have corank `0`.

A map has a Cusp, or a 2D Morse, singularity at the points where its `4`-jet lies in the
stratum.

See more: schommer-pries-thesis-2d-extended-tqft p.72
See more: schommer-pries-thesis-2d-extended-tqft p.70; schommer-pries-thesis-2d-extended-tqft p.72
Convention: two sets of `4`-jets indexed by `Bool` (`true`: 2D Morse), both strata of `strataInCoordinates`, the table in coordinates; `S[011],0` is read as the 2D Morse stratum `S[011],[000]` of the table on p.53, so the 2D Morse relation jets `S[011],[100]` are left out; `M` is any manifold; the graphics are not part of the definition. -/
def cuspMorseStratum : Bool → Set (JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 4)
  | false => truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
      truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0
  | true => truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 0

end JetSpace

end Manifold
