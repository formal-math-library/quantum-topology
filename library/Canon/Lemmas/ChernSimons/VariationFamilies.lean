/-
Smooth families of variations of connections on a surface bundle.
-/
import Canon.ChernSimons.Classical.Prequantum

/-!
# Families of variations

The variations of the connections on a surface bundle form a vector space; a family of them with
parameters in a vector space is smooth when its values are smooth in the parameter and the tangent
vector together, as for families of connections.

## Main definitions and results

* `ChernSimons.SurfaceBundle.IsSmoothVariationFamily`
* `ChernSimons.SurfaceBundle.IsSmoothVariationFamily.add`, `smul`, `comp`
* `ChernSimons.SurfaceBundle.IsSmoothFamily.comp`
-/

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] (P : SurfaceBundle I G)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A family of variations with parameters in the vector space `V` is smooth: the number `a_v(w)`
is smooth in the parameter and the tangent vector `w` together. -/
def IsSmoothVariationFamily (a : V → P.Variation) : Prop :=
  ContMDiff (𝓘(ℝ, V).prod P.IQ.tangent) 𝓘(ℝ, E) ∞ fun z : V × TangentBundle P.IQ P.bundle.E =>
    @id E ((a z.1).1 z.2.1 z.2.2)

variable {P}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem IsSmoothVariationFamily.add {a b : V → P.Variation} (ha : P.IsSmoothVariationFamily a)
    (hb : P.IsSmoothVariationFamily b) : P.IsSmoothVariationFamily (a + b) :=
  ContMDiff.add (G := E) ha hb

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem IsSmoothVariationFamily.smul {f : V → ℝ} (hf : ContDiff ℝ ∞ f) {a : V → P.Variation}
    (ha : P.IsSmoothVariationFamily a) : P.IsSmoothVariationFamily (fun v => f v • a v) :=
  (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E)).smul contDiff_snd).contMDiff).comp
    ((hf.contMDiff.comp contMDiff_fst).prodMk_space ha)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem IsSmoothVariationFamily.comp {a : V → P.Variation} (ha : P.IsSmoothVariationFamily a)
    {r : W → V} (hr : ContDiff ℝ ∞ r) : P.IsSmoothVariationFamily (a ∘ r) :=
  ContMDiff.comp ha (hr.contMDiff.prodMap contMDiff_id)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem IsSmoothFamily.comp {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {r : W → V}
    (hr : ContDiff ℝ ∞ r) : P.IsSmoothFamily (γ ∘ r) :=
  ContMDiff.comp hγ (hr.contMDiff.prodMap contMDiff_id)

end ChernSimons.SurfaceBundle
