/-
Smooth families of connections as single connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Families

/-!
# Smooth families of connections are single connections

Let `P → Σ` be a principal bundle over a closed surface and `A_v` connections on it with
parameters `v` in a vector space `V`. The family is smooth exactly when the product bundle
`V × P → V × Σ` has a connection that is `A_v` on the slice at every `v` and has no component
along the parameters.

## Main results

* `ChernSimons.SurfaceBundle.isSmoothFamily_iff_exists_connection`
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {P : SurfaceBundle I G} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The charts of the total space of `V × P → V × Σ`. -/
local instance : ChartedSpace (ModelProd V P.HQ)
    (P.bundle.prod V (Homeomorph.refl (V × P.surface.carrier))).E :=
  P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := V) V

/-- The total space of `V × P → V × Σ` is a manifold. -/
local instance : IsManifold (𝓘(ℝ, V).prod P.IQ) ∞
    (P.bundle.prod V (Homeomorph.refl (V × P.surface.carrier))).E :=
  P.bundle.isManifold_prodTotal P.IQ 𝓘(ℝ, V) V

/-- **A smooth family is one connection on the product.** A family of connections is smooth
exactly when the product bundle `V × P → V × Σ` has a connection that vanishes on the directions
of the parameters and is the member `γ v` of the family on the slice at every `v`. -/
theorem isSmoothFamily_iff_exists_connection (γ : V → P.Connection) :
    P.IsSmoothFamily γ ↔
      ∃ C : (P.bundle.prod V (Homeomorph.refl (V × P.surface.carrier))).connections I
          (𝓘(ℝ, V).prod P.IQ) (P.isSmooth.prod 𝓘(ℝ, V) V),
        ∀ (v : V) (q : P.bundle.E), (∀ u : V, C.1 (v, q) ((u, 0) : V × P.EQ) = 0) ∧
          ∀ w : P.EQ, C.1 (v, q) ((0, w) : V × P.EQ) = (γ v).1 q w := by
  refine ⟨fun h => ⟨⟨familyConnection 𝓘(ℝ, V) γ, isConnection_familyConnection h⟩,
    fun v q => ⟨fun u => ?_, fun w => ?_⟩⟩, ?_⟩
  · have e : mfderiv (𝓘(ℝ, V).prod P.IQ) P.IQ (Prod.snd : V × P.bundle.E → P.bundle.E) (v, q)
        ((u, 0) : V × P.EQ) = 0 := by rw [mfderiv_snd]; rfl
    exact (congrArg ((γ v).1 q) e).trans (map_zero _)
  · have e : mfderiv (𝓘(ℝ, V).prod P.IQ) P.IQ (Prod.snd : V × P.bundle.E → P.bundle.E) (v, q)
        ((0, w) : V × P.EQ) = w := by rw [mfderiv_snd]; rfl
    exact congrArg ((γ v).1 q) e
  · rintro ⟨C, hC⟩
    have hz : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ fun v : V => (⟨v, 0⟩ : TangentBundle 𝓘(ℝ, V) V) :=
      contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, V) : V → Type)
    have hs := contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, V)) (M := V) (I' := P.IQ)
      (M' := P.bundle.E) (n := ∞)
    exact (C.2.contMDiff.comp (hs.comp ((hz.comp contMDiff_fst).prodMk contMDiff_snd))).congr
      fun z => ((hC z.1 z.2.1).2 z.2.2).symm

end ChernSimons.SurfaceBundle
