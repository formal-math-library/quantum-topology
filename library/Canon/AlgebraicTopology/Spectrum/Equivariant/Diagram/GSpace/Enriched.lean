import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Topology.CompactOpen

universe u

open CategoryTheory

namespace ContAction.Based
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action map `G × A → A` of a based `G`-space, curried: `g ↦ act X g` is continuous into
the compact-open topology (the library's plain compact-open topology, not the source's
compactly generated one).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem continuous_act (X : Based G) : Continuous fun g : G => act X g :=
  ContinuousMap.continuous_of_continuous_uncurry _ X.right.property.1

namespace Arrows

/-- `T_G(A, B)` is a `G`-space: the conjugation action `G × T_G(A, B) → T_G(A, B)` is jointly
continuous when `A` is locally compact and `G` is a topological group. Regime: the source's
`F(A, B)` is compactly generated; here `T_G(A, B)` has the plain compact-open topology, and
`LocallyCompactSpace` on the source replaces compact generation (a narrower regime). No
hypothesis is put on the target. This is one law of the enrichment, not the bundled enrichment.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem continuous_smul [IsTopologicalGroup G] (X Y : Arrows G)
    [LocallyCompactSpace X.obj.right.obj.V] :
    Continuous fun p : G × (X ⟶ Y) => p.1 • p.2 := by
  have hX : Continuous fun q : G × X.obj.right.obj.V => act X.obj q.1 q.2 :=
    X.obj.right.property.1
  have hY : Continuous fun q : G × Y.obj.right.obj.V => act Y.obj q.1 q.2 :=
    Y.obj.right.property.1
  have hx : Continuous fun q : (G × (X ⟶ Y)) × X.obj.right.obj.V => act X.obj q.1.1⁻¹ q.2 :=
    hX.comp ((continuous_inv.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have hf : Continuous fun q : (G × (X ⟶ Y)) × X.obj.right.obj.V =>
      q.1.2.1 (act X.obj q.1.1⁻¹ q.2) :=
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk hx)
  have h : Continuous fun q : (G × (X ⟶ Y)) × X.obj.right.obj.V =>
      act Y.obj q.1.1 (q.1.2.1 (act X.obj q.1.1⁻¹ q.2)) :=
    hY.comp ((continuous_fst.comp continuous_fst).prodMk hf)
  exact (ContinuousMap.continuous_of_continuous_uncurry _ h).subtype_mk _

/-- Composition `T_G(A, B) × T_G(B, C) → T_G(A, C)` is continuous when `B` is locally compact.
Regime: `LocallyCompactSpace` on the middle space, with the plain compact-open topology, replaces
the print's compactly generated spaces (a narrower regime). Its equivariance stands as
`ContAction.Based.Arrows.smul_comp` (`...Diagram.Basic`), not restated here.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose (the
category `T_G` of `G`-spaces with non-equivariant arrows and its composition).
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem continuous_comp (X Y Z : Arrows G) [LocallyCompactSpace Y.obj.right.obj.V] :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  (ContinuousMap.continuous_comp'.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The units `𝟙 A ∈ T_G(A, A)` are `G`-fixed (`G`-maps `S⁰ → T_G(A, A)`). No topological
hypothesis is needed.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose (the
category `T_G` of `G`-spaces with non-equivariant arrows and its units).
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem smul_id (X : Arrows G) (g : G) : g • 𝟙 X = 𝟙 X :=
  hom_ext fun x => by
    change act X.obj g (act X.obj g⁻¹ x) = x
    change ((X.obj.right.obj.ρ g⁻¹ ≫ X.obj.right.obj.ρ g : X.obj.right.obj.V ⟶ _)).hom x = x
    rw [← End.mul_def, ← map_mul, mul_inv_cancel, map_one]
    rfl

end Arrows
end ContAction.Based
