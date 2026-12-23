import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The smooth singular chain complex of a manifold

The smooth singular simplices of a smooth manifold `M` are the smooth maps from the standard
simplices to `M`. They span free abelian groups, and the alternating sum of the faces makes
these groups a chain complex, `Manifold.smoothSingularChainComplex`.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

/-- A map `σ` from the standard `k`-simplex, the convex hull of the basis vectors of `ℝ^{k+1}`,
to `M` is smooth when it is the restriction of a map that is smooth on an open neighbourhood of
the simplex in `ℝ^{k+1}`. -/
def IsSmoothOnSimplex (k : ℕ) (σ : stdSimplex ℝ (Fin (k + 1)) → M) : Prop :=
  ∃ (U : Set (Fin (k + 1) → ℝ)) (g : (Fin (k + 1) → ℝ) → M),
    IsOpen U ∧ stdSimplex ℝ (Fin (k + 1)) ⊆ U ∧ ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ g U ∧
      ∀ x : stdSimplex ℝ (Fin (k + 1)), g x = σ x

/-- The smooth singular `k`-simplices of `M`: the smooth maps from the standard `k`-simplex to
`M`. Each of them extends to a smooth map from a neighbourhood of the standard simplex to `M`.

If `M` has no boundary and is modelled on a Banach space, these are all maps that are smooth on the
closed simplex (`Manifold.isSmoothOnSimplex_iff_isClassWithinSimplex`). If `M` has a boundary, such
a map can leave it transversally, and then it is not among them. What is built on the simplices of
`M` does not depend on this. The inclusion of the chain complex in that of all maps that are smooth
on the closed simplex is a homotopy equivalence
(`Manifold.DeRhamPeriods.exists_homotopyEquiv_hom_eq_incl`), and these are the same for both:
* the integral classes of positive degree (`Manifold.DeRhamPeriods.bijective_restrictClass`),
* the differential characters (`Manifold.DeRhamPeriods.bijOn_comp_inclCycles`),
* the exponentiated Chern–Simons action
  (`ChernSimons.UniversalData.isExponentiatedAction_iff_isClassWithinSimplex`),
* the lines of the Wess–Zumino–Witten model
  (`FurtherTheory.WessZuminoWitten.mem_line_iff_closedSmoothChains`). -/
def SmoothSimplex (k : ℕ) : Type u :=
  {σ : stdSimplex ℝ (Fin (k + 1)) → M // IsSmoothOnSimplex I M k σ}

variable {I M} in
/-- The composite of a smooth singular simplex with the affine map of standard simplices that
sends the vertex `e_j` to the vertex `e_{f j}`. -/
noncomputable def SmoothSimplex.comap {k m : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (σ : SmoothSimplex I M k) : SmoothSimplex I M m :=
  ⟨σ.1 ∘ stdSimplex.map f, by
    obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
    refine ⟨FunOnFinite.linearMap ℝ ℝ f ⁻¹' U, g ∘ FunOnFinite.linearMap ℝ ℝ f,
      hU.preimage (FunOnFinite.continuous_linearMap ℝ ℝ f),
      fun x hx => hsub (stdSimplex.image_linearMap f ⟨x, hx, rfl⟩), ?_,
      fun x => hσ (stdSimplex.map f x)⟩
    have hlin : ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        (FunOnFinite.linearMap ℝ ℝ f) :=
      (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ f)).contMDiff
    exact hg.comp hlin.contMDiffOn fun _ hx => hx⟩

variable {I M} in
theorem SmoothSimplex.comap_id {k : ℕ} (σ : SmoothSimplex I M k) : σ.comap id = σ :=
  Subtype.ext (funext fun x => congrArg σ.1 (stdSimplex.map_id_apply x))

variable {I M} in
theorem SmoothSimplex.comap_comap {k m n : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (g : Fin (n + 1) → Fin (m + 1)) (σ : SmoothSimplex I M k) :
    (σ.comap f).comap g = σ.comap (f ∘ g) :=
  Subtype.ext (funext fun x => congrArg σ.1 (stdSimplex.map_comp_apply g f x))

/-- The free abelian groups on the smooth singular simplices of `M`, with the maps induced by
composition with the affine maps of standard simplices: a simplicial abelian group. -/
noncomputable def smoothSingularChains : SimplicialObject (ModuleCat.{u} ℤ) where
  obj n := ModuleCat.of ℤ (SmoothSimplex I M n.unop.len →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (SmoothSimplex.comap f.unop.toOrderHom))
  map_id n := by
    ext σ : 3
    simp only [ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    exact congrArg (Finsupp.single · 1) (SmoothSimplex.comap_id σ)
  map_comp f g := by
    ext σ : 3
    simp only [ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      ModuleCat.hom_comp]
    exact congrArg (Finsupp.single · 1)
      (SmoothSimplex.comap_comap f.unop.toOrderHom g.unop.toOrderHom σ).symm

/-- The smooth singular chain complex `C_*(M)` of a smooth manifold `M`. In degree `k` it is the
free abelian group on the smooth maps `σ` from the standard `k`-simplex to `M`. The `i`-th face
of `σ` is its composite with the affine inclusion of the standard `(k-1)`-simplex that sends the
vertices in order to the vertices other than `e_i`, and the boundary of `σ` is the alternating
sum `∑ i, (-1) ^ i • ∂_i σ` of its faces. If `M` has a boundary, further maps are smooth on the
closed simplex; the inclusion in the complex with these maps as further simplices is a homotopy
equivalence (`Manifold.DeRhamPeriods.exists_homotopyEquiv_hom_eq_incl`).
See more: goldman-invariant-functions p.12
Convention: a map from a standard simplex is smooth when it extends to a smooth map on an open neighbourhood of the simplex in `ℝ^{k+1}`. -/
noncomputable def smoothSingularChainComplex [IsManifold I ∞ M] : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (smoothSingularChains I M)

end Manifold
