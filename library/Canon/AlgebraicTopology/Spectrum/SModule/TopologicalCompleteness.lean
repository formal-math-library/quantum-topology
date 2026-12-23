import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Canon.CategoryTheory.Enriched.Limits.Weighted
import Canon.Topology.Category.CompactlyGenerated.Closed
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Topology.Category.TopCat.Monoidal

universe w u u₁ v₁

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory

namespace Enriched

section Copower

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] {K : Type u₁} [Category.{v₁} K]
  [EnrichedOrdinaryCategory V K]
  (ht : ∀ (v : V) (m : K), ∃ (t : K) (e : v ⟶ (m ⟶[V] t)), IsTensor v m t e)

/-- The chosen tensors `(v, m) ↦ v ⊙ m` of a tensored `V`-category `K` as a bifunctor
`V ⥤ K ⥤ K`, acting on maps by `copowerMap`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter VII.
See more: Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §3.1; Loregian, This is the (co)end, my only (co)friend (arXiv v4),
arXiv:1501.02503, Definition 2.3.
Catalogue: ht-def-geometric-realization-of-a-simplicial-object-internal-coend. -/
noncomputable def copowerBifunctor : V ⥤ K ⥤ K where
  obj v :=
    { obj m := copowerObj V ht v m
      map g := copowerMap V ht (𝟙 v) g
      map_id m := copowerMap_id V ht v m
      map_comp g g' := by rw [copowerMap_comp, Category.comp_id] }
  map a :=
    { app m := copowerMap V ht a (𝟙 m)
      naturality m m' g := by
        simp only [copowerMap_comp, Category.id_comp, Category.comp_id] }
  map_id v := by ext m; exact copowerMap_id V ht v m
  map_comp a a' := by
    ext m
    exact ((copowerMap_comp V ht a a' (𝟙 m) (𝟙 m)).trans (by rw [Category.comp_id])).symm

end Copower

end Enriched

namespace SimplicialObject

variable {ℰ : Type u₁} [Category.{v₁} ℰ] [EnrichedOrdinaryCategory KTop.{w} ℰ]
  (ht : ∀ (K : KTop.{w}) (E : ℰ), ∃ (t : ℰ) (e : K ⟶ (E ⟶[KTop.{w}] t)),
    Enriched.IsTensor K E t e)

/-- The topological simplices `Δ^q`, as compactly generated spaces. -/
noncomputable def topologicalSimplices : SimplexCategory ⥤ KTop.{w} :=
  SimplexCategory.toTop ⋙ TopCat.toGeneratedByTopCat

/-- The *internal geometric realization* `|X|_ℰ = ∫^q Δ^q ⊙ X_q` of a simplicial object `X` of a
category `ℰ` tensored over compactly generated spaces: the coend, formed in `ℰ`, of the tensors of
the topological simplices `Δ^q` with the levels `X_q`, for the chosen tensors `ht`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter VII.
See more: Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §3.1; Loregian, This is the (co)end, my only (co)friend (arXiv v4),
arXiv:1501.02503, Definition 2.3.
Catalogue: ht-def-geometric-realization-of-a-simplicial-object-internal-coend. -/
noncomputable def internalRealization (X : SimplicialObject ℰ)
    [HasCoend (functorTensorProductDiagram (Enriched.copowerBifunctor KTop.{w} ht)
      (unopUnop SimplexCategory ⋙ topologicalSimplices) X)] : ℰ :=
  functorTensorProduct (Enriched.copowerBifunctor KTop.{w} ht)
    (unopUnop SimplexCategory ⋙ topologicalSimplices) X

end SimplicialObject

namespace Enriched

variable {ℰ : Type u₁} [Category.{v₁} ℰ] [EnrichedOrdinaryCategory TopCat.{w} ℰ]

/-- The point `0` of the unit interval, as a map `∗ ⟶ I` out of the unit of `TopCat`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter VII.
See more: May, Sigurdsson, Parametrized homotopy theory, arXiv:math/0411656, §4.2, opening paragraphs.
Catalogue: ht-def-homotopy-of-maps-internal-to-a-tensored-category. -/
noncomputable def intervalZero : 𝟙_ TopCat.{w} ⟶ TopCat.I.{w} :=
  TopCat.ofHom (ContinuousMap.const _ (ULift.up 0))

/-- The point `1` of the unit interval, as a map `∗ ⟶ I` out of the unit of `TopCat`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter VII.
See more: May, Sigurdsson, Parametrized homotopy theory, arXiv:math/0411656, §4.2, opening paragraphs.
Catalogue: ht-def-homotopy-of-maps-internal-to-a-tensored-category. -/
noncomputable def intervalOne : 𝟙_ TopCat.{w} ⟶ TopCat.I.{w} :=
  TopCat.ofHom (ContinuousMap.const _ (ULift.up 1))

/-- A *homotopy* from `f` to `g : A ⟶ B` in a category `ℰ` tensored over spaces: a map
`h : I ⊙ A ⟶ B` out of a tensor `(t, e)` of `A` with the unit interval `I` (`he`), whose
restrictions along `0, 1 : ∗ ⟶ I` — the points `e(s) ≫ h` of `ℰ(A, B)` of the enriched adjunct
`I → ℰ(A, B)` of `h` — are `f` and `g`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter VII.
See more: May, Sigurdsson, Parametrized homotopy theory, arXiv:math/0411656, §4.2, opening paragraphs.
Catalogue: ht-def-homotopy-of-maps-internal-to-a-tensored-category. -/
structure TensorHomotopy {A B t : ℰ} {e : TopCat.I.{w} ⟶ (A ⟶[TopCat.{w}] t)}
    (he : IsTensor TopCat.I.{w} A t e) (f g : A ⟶ B) where
  /-- The homotopy `h : I ⊙ A ⟶ B`. -/
  hom : t ⟶ B
  /-- At `0 ∈ I` the homotopy is `f`. -/
  hom_zero : intervalZero ≫ e ≫ eHomWhiskerLeft TopCat.{w} A hom = eHomEquiv TopCat.{w} f
  /-- At `1 ∈ I` the homotopy is `g`. -/
  hom_one : intervalOne ≫ e ≫ eHomWhiskerLeft TopCat.{w} A hom = eHomEquiv TopCat.{w} g

end Enriched

end CategoryTheory
