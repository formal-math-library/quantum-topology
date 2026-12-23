import Canon.AlgebraicTopology.FactorizationHomology.Surface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Homotopy.Product
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

open CategoryTheory Bicategory Topology

noncomputable section

namespace OrientedMfldCorners

/-- A surface with corners is locally compact (it is charted on the closed quadrant, a
closed subset of `ℝ²`). Needed for the joint continuity of composition of embeddings.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
instance locallyCompactSpace (M : OrientedMfldCorners) : LocallyCompactSpace M.carrier := by
  have : LocallyCompactSpace (EuclideanQuadrant 2) := by
    have hc : IsClosed {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
    exact hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact ChartedSpace.locallyCompactSpace (EuclideanQuadrant 2) M.carrier

/-- An embedding as a continuous map (the map that induces the topology of `Emb(M, N)`).
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
def toContinuousMap {M N : OrientedMfldCorners} (f : M ⟶ N) : C(M.carrier, N.carrier) :=
  ⟨f.1, f.2.1.continuous⟩

/-- The map `f ↦ toContinuousMap f` is continuous (it induces the topology).
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem continuous_toContinuousMap (M N : OrientedMfldCorners) :
    Continuous (toContinuousMap : (M ⟶ N) → C(M.carrier, N.carrier)) :=
  continuous_induced_dom

/-- Composition `Emb(L, M) × Emb(M, N) → Emb(L, N)` is jointly continuous.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem continuous_comp (L M N : OrientedMfldCorners) :
    Continuous fun p : (L ⟶ M) × (M ⟶ N) => p.1 ≫ p.2 := by
  refine continuous_induced_rng.2 ?_
  exact ContinuousMap.continuous_comp'.comp
    (((continuous_toContinuousMap L M).comp continuous_fst).prodMk
      ((continuous_toContinuousMap M N).comp continuous_snd))

/-- Composition as a continuous map on the product of embedding spaces.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
def compMap (L M N : OrientedMfldCorners) : C((L ⟶ M) × (M ⟶ N), L ⟶ N) :=
  ⟨fun p => p.1 ≫ p.2, continuous_comp L M N⟩

/-- Precomposition `g ↦ f ≫ g` with a fixed embedding `f`, as a continuous map.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
def precompMap {L M : OrientedMfldCorners} (f : L ⟶ M) (N : OrientedMfldCorners) :
    C(M ⟶ N, L ⟶ N) :=
  (compMap L M N).comp ⟨fun g => (f, g), by fun_prop⟩

/-- Postcomposition `f ↦ f ≫ g` with a fixed embedding `g`, as a continuous map.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
def postcompMap (L : OrientedMfldCorners) {M N : OrientedMfldCorners} (g : M ⟶ N) :
    C(L ⟶ M, L ⟶ N) :=
  (compMap L M N).comp ⟨fun f => (f, g), by fun_prop⟩

end OrientedMfldCorners

/-- The `(2,1)`-truncation of `Mfld_2^{or}`: the objects are those of `OrientedMfldCorners`
(wrapped, so that the bicategory does not clash with the 1-category of embeddings); a 1-morphism
`M ⟶ N` is an oriented embedding, seen in the fundamental groupoid of `Emb(M, N)`; a 2-morphism is
a path of embeddings (an isotopy) up to homotopy rel endpoints.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
@[ext]
structure IsotopyMfldCorners where
  /-- The underlying surface. -/
  as : OrientedMfldCorners

namespace IsotopyMfldCorners

open OrientedMfldCorners

/-- The 1-morphisms are the points of the fundamental groupoids of the embedding spaces,
composed by composing embeddings.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
instance categoryStruct : CategoryStruct IsotopyMfldCorners where
  Hom M N := FundamentalGroupoid (M.as ⟶ N.as)
  id M := ⟨𝟙 M.as⟩
  comp f g := ⟨f.as ≫ g.as⟩

/-- The hom-groupoid `M ⟶ N` is the fundamental groupoid of `Emb(M, N)`: its morphisms
are isotopies up to homotopy rel endpoints.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
instance homGroupoid (M N : IsotopyMfldCorners) : Groupoid (M ⟶ N) :=
  inferInstanceAs (Groupoid (FundamentalGroupoid (M.as ⟶ N.as)))

/-- Left whiskering `f ◁ η`, the image of the isotopy class `η` under `g ↦ f ≫ g`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
def whiskerLeftCell {L M N : IsotopyMfldCorners} (f : L ⟶ M) {g h : M ⟶ N} (η : g ⟶ h) :
    (f ≫ g ⟶ f ≫ h) :=
  Path.Homotopic.Quotient.map η (precompMap f.as N.as)

/-- Right whiskering `η ▷ h`, the image of the isotopy class `η` under `f ↦ f ≫ h`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
def whiskerRightCell {L M N : IsotopyMfldCorners} {f g : L ⟶ M} (η : f ⟶ g) (h : M ⟶ N) :
    (f ≫ h ⟶ g ≫ h) :=
  Path.Homotopic.Quotient.map η (postcompMap L.as h.as)

/-- The image of a composite of path classes is the composite of the images.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem quotientMap_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y z : X}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z) (F : C(X, Y)) :
    (a.trans b).map F = (a.map F).trans (b.map F) := by
  rcases a with ⟨p⟩
  rcases b with ⟨q⟩
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q F.continuous)

/-- `𝟙 ≫ γ ≫ 𝟙 = γ` for path classes.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem quotient_refl_trans_trans_refl {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path.Homotopic.Quotient x y) :
    (Path.Homotopic.Quotient.refl x).trans (γ.trans (Path.Homotopic.Quotient.refl y)) = γ := by
  rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]

/-- `𝟙 ≫ 𝟙 ≫ 𝟙 = 𝟙 ≫ 𝟙` for constant path classes (the pentagon of identities).

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem quotient_refl_trans_refl_trans {X : Type*} [TopologicalSpace X] {x : X} :
    (Path.Homotopic.Quotient.refl x).trans
        ((Path.Homotopic.Quotient.refl x).trans (Path.Homotopic.Quotient.refl x)) =
      (Path.Homotopic.Quotient.refl x).trans (Path.Homotopic.Quotient.refl x) := by
  rw [Path.Homotopic.Quotient.refl_trans]

/-- The interchange law for the image of product classes under a map out of a product.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem quotient_prod_exchange {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x x' : X} {y y' : Y} (a : Path.Homotopic.Quotient x x')
    (b : Path.Homotopic.Quotient y y') (Φ : C(X × Y, Z)) :
    ((Path.Homotopic.prod (Path.Homotopic.Quotient.refl x) b).map Φ).trans
        ((Path.Homotopic.prod a (Path.Homotopic.Quotient.refl y')).map Φ) =
      ((Path.Homotopic.prod a (Path.Homotopic.Quotient.refl y)).map Φ).trans
        ((Path.Homotopic.prod (Path.Homotopic.Quotient.refl x') b).map Φ) := by
  rw [← quotientMap_trans, ← quotientMap_trans, Path.Homotopic.comp_prod_eq_prod_comp,
    Path.Homotopic.comp_prod_eq_prod_comp, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

variable {L M N : IsotopyMfldCorners}

/-- Left whiskering is the image of the product class `(𝟙 f, η)` under composition.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem whiskerLeftCell_eq (f : L ⟶ M) {g h : M ⟶ N} (η : g ⟶ h) :
    whiskerLeftCell f η =
      (Path.Homotopic.prod (Path.Homotopic.Quotient.refl f.as) η).map
        (compMap L.as M.as N.as) := by
  rcases η with ⟨q⟩
  rfl

/-- Right whiskering is the image of the product class `(η, 𝟙 h)` under composition.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem whiskerRightCell_eq {f g : L ⟶ M} (η : f ⟶ g) (h : M ⟶ N) :
    whiskerRightCell η h =
      (Path.Homotopic.prod η (Path.Homotopic.Quotient.refl h.as)).map
        (compMap L.as M.as N.as) := by
  rcases η with ⟨p⟩
  rfl

/-- The interchange law of the whiskerings: both composites are the image of the
product class `(η, θ)` under the (jointly continuous) composition of embeddings.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
theorem whisker_exchange_cell {f g : L ⟶ M} {h i : M ⟶ N} (η : f ⟶ g) (θ : h ⟶ i) :
    (whiskerLeftCell f θ).trans (whiskerRightCell η i) =
      (whiskerRightCell η h).trans (whiskerLeftCell g θ) := by
  rw [whiskerLeftCell_eq, whiskerRightCell_eq, whiskerRightCell_eq, whiskerLeftCell_eq]
  exact quotient_prod_exchange η θ (compMap L.as M.as N.as)

/-- The `(2,1)`-truncation of `Mfld_2^{or}` as a bicategory: hom-groupoids the fundamental
groupoids of the embedding spaces, horizontal composition the composition of embeddings (strictly
associative and unital: associator and unitors are identities), whiskering the image of an isotopy
class under pre- or post-composition. In the print, `Mfld_2^{or}` is the `(∞,1)`-category of the
topological category of embedding spaces; this is its truncation to isotopies up to homotopy, what
a functor into a `(2,1)`-category such as `Pr` sees.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
instance bicategory : Bicategory IsotopyMfldCorners where
  whiskerLeft f _ _ η := whiskerLeftCell f η
  whiskerRight η h := whiskerRightCell η h
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp f _ _ _ η θ := quotientMap_trans η θ _
  id_whiskerLeft η := by
    rcases η with ⟨q⟩
    exact (quotient_refl_trans_trans_refl _).symm
  comp_whiskerLeft f g _ _ η := by
    rcases η with ⟨q⟩
    exact (quotient_refl_trans_trans_refl _).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight η θ i := quotientMap_trans η θ _
  whiskerRight_id η := by
    rcases η with ⟨q⟩
    exact (quotient_refl_trans_trans_refl _).symm
  whiskerRight_comp η g h := by
    rcases η with ⟨q⟩
    exact (quotient_refl_trans_trans_refl _).symm
  whisker_assoc {a _ _ d} f _ _ η h := by
    rcases η with ⟨q⟩
    exact (quotient_refl_trans_trans_refl (X := a.as ⟶ d.as) _).symm
  whisker_exchange η θ := whisker_exchange_cell η θ
  pentagon _ _ _ _ := quotient_refl_trans_refl_trans
  triangle f g := Path.Homotopic.Quotient.refl_trans _

end IsotopyMfldCorners

/-- The `(2,1)`-truncation of `Disk_{2,∂}^{or}` (`bdry`) and `Disk_2^{or}`: the full
sub-bicategory of `IsotopyMfldCorners` on the finite disjoint unions of disks, with isotopy
classes as 2-morphisms.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1,
unnumbered.

Catalogue: qt-def-distinguished-object-quantum-structure-sheaf-of-factorizatio. -/
abbrev IsotopyCornerDisc (bdry : Bool) :=
  Bicategory.InducedBicategory IsotopyMfldCorners
    (fun X : CornerDisc bdry => (⟨X.obj⟩ : IsotopyMfldCorners))
