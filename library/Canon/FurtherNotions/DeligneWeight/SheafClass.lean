/-
The singular cohomology classes that belong to cocycles of the constant sheaf.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Resolution
import Canon.FurtherNotions.DeligneWeight.Godement

/-!
# Singular cohomology and the cohomology of the constant sheaf

The cohomology of a space `M` with coefficients in the constant sheaf `ℚ` is that of the global
sections of Godement's resolution of `ℚ`.  On a locally contractible metrizable space it is the
singular cohomology: the complex `S` of the presheaves of singular cochains is then another
resolution of `ℚ`, and both complexes map to `RΓ(M, S)`.

## Main definitions

* `ComparisonTheorems.DeligneWeight.singularClasses N`: the singular cohomology classes of `M` that belong
  to the cocycles in a space `N` of sections of Godement's resolution of `ℚ`.
-/

open AlgebraicTopology CategoryTheory FarTopology.CochainSheaf Opposite TopologicalSpace

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {M : Type} [TopologicalSpace M]

/-- The map from the singular cochains of `M` to the complex `RΓ(M, S)`. -/
def ofSingular (i : ℕ) :
    singularCochain M ℚ i →ₗ[ℚ] DerivedSections (cochainPresheaf ℚ (TopCat.of M)) :=
  LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ i ∘ₗ
    ((toDiscontinuous (cochainPresheaf ℚ (TopCat.of M) i)).app (op ⊤)).hom ∘ₗ
      singularCochainMap ℚ ℚ i (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens M), M))

/-- The map from the sections of Godement's resolution of `ℚ` on `M` to the complex `RΓ(M, S)`, with
the constants as singular cochains of degree `0`. -/
def ofConstant (i : ℕ) : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤) →ₗ[ℚ]
    DerivedSections (cochainPresheaf ℚ (TopCat.of M)) :=
  LinearMap.single ℚ _ i ∘ₗ LinearMap.single ℚ _ 0 ∘ₗ
    ((godementMap (constantPresheafHom ℚ (TopCat.of M)) (i + 1)).app (op ⊤)).hom

/-- The singular cohomology classes of `M` that belong to the cocycles in the space `N` of sections of
Godement's resolution of `ℚ`: a singular cocycle of the class and such a cocycle are cohomologous in
the complex `RΓ(M, S)`. -/
def singularClasses {i : ℕ}
    (N : Submodule ℚ ((godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤))) :
    Submodule ℚ (singularCohomologyB ℚ M ℚ i) :=
  (((N ⊓ LinearMap.ker ((godementCoboundary _ (i + 1)).app (op ⊤)).hom).map (ofConstant i) ⊔
    LinearMap.range (DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)))).comap
      (ofSingular i ∘ₗ (singularCocyclesB ℚ M ℚ i).subtype)).map (Submodule.mkQ _)

theorem singularClasses_mono {i : ℕ}
    {N N' : Submodule ℚ ((godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤))}
    (h : N ≤ N') : singularClasses N ≤ singularClasses N' :=
  Submodule.map_mono (Submodule.comap_mono (sup_le_sup_right
    (Submodule.map_mono (inf_le_inf_right _ h)) _))

end ComparisonTheorems.DeligneWeight
