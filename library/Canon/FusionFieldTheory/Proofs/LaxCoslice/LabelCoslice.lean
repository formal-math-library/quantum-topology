import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.FusionFieldTheory.Proofs.LaxCoslice.MarkMapComposition

/-!
# Objects under the units and maps of labels

The functors between the categories of objects under an object which the maps of labels give
compose strictly as the maps of labels do.

## Main results

* `FusionFieldTheory.labelCoslice_map_comp`, `labelCoslice_map_id`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- Maps of marked spaces with the same maps of spaces and of marks are equal. -/
theorem markMap_ext {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {σ' : W' _⦋0⦌ ⟶ Bridge.discreteSpace S'}
    {h : IsMarked σ} {h' : IsMarked σ'} {F G : MarkMap h h'} (hs : F.space = G.space)
    (hm : F.marks = G.marks) : F = G := by
  cases F
  cases G
  cases hs
  cases hm
  rfl

/-- The marked maps of labels compose as the maps of labels do. -/
theorem comp_labelMarkMap {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''}
    (e : g ≫ g' = h) :
    MarkMapComposition.comp (labelMarkMap hC g) (labelMarkMap hC g') = labelMarkMap hC h := by
  refine markMap_ext (pinnedMap_cellsMap_comp e).symm ?_
  subst e
  funext x
  show _ = mapPoint (cellsMap 1 (C.map (g ≫ g'))) x
  rw [C.map_comp]
  rfl

/-- The functors under an object of maps of labels compose as the maps do. -/
theorem labelCoslice_map_comp {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''}
    (e : g ≫ g' = h) {o : LabelBicat hC k} {o' : LabelBicat hC k'} {o'' : LabelBicat hC k''}
    (ho : (labelMap hC g).obj o = o') (ho' : (labelMap hC g').obj o' = o'')
    (ho'' : (labelMap hC h).obj o = o'') :
    BicatCoslice.map (labelMap hC g) ho ⋙ BicatCoslice.map (labelMap hC g') ho' =
      BicatCoslice.map (labelMap hC h) ho'' := by
  have key : ∀ (F : MarkMap (isMarked_label hC k) (isMarked_label hC k''))
      (_ : MarkMapComposition.comp (labelMarkMap hC g) (labelMarkMap hC g') = F)
      (hF : F.pseudofunctor.obj o = o''),
      BicatCoslice.map (labelMap hC g) ho ⋙ BicatCoslice.map (labelMap hC g') ho' =
        BicatCoslice.map F.pseudofunctor hF := by
    rintro F rfl hF
    exact MarkMapComposition.map_pseudofunctor_comp _ _ ho ho' hF
  exact key _ (comp_labelMarkMap hC e) ho''

/-- Equal functors under an object take an arrow to conjugate arrows. -/
theorem labelCoslice_map_map_map {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''}
    {h : k ⟶ k''} (e : g ≫ g' = h) {o : LabelBicat hC k} {o' : LabelBicat hC k'}
    {o'' : LabelBicat hC k''} (ho : (labelMap hC g).obj o = o')
    (ho' : (labelMap hC g').obj o' = o'') (ho'' : (labelMap hC h).obj o = o'')
    {X Y : BicatCoslice o} (f : X ⟶ Y) :
    (BicatCoslice.map (labelMap hC g') ho').map ((BicatCoslice.map (labelMap hC g) ho).map f) =
      eqToHom (Functor.congr_obj (labelCoslice_map_comp hC e ho ho' ho'') X) ≫
        (BicatCoslice.map (labelMap hC h) ho'').map f ≫
        eqToHom (Functor.congr_obj (labelCoslice_map_comp hC e ho ho' ho'') Y).symm :=
  Functor.congr_hom (labelCoslice_map_comp hC e ho ho' ho'') f

/-- The functor under an object of the identity of labels is the identity. -/
theorem labelCoslice_map_id {k : SegalGamma} {o : LabelBicat hC k}
    (ho : (labelMap hC (𝟙 k)).obj o = o) :
    BicatCoslice.map (labelMap hC (𝟙 k)) ho = 𝟭 (BicatCoslice o) := by
  have hid : labelMarkMap hC (𝟙 k) = MarkMapComposition.idMap (isMarked_label hC k) :=
    markMap_ext (by
      show pinnedMap (cellsMap 1 (C.map (𝟙 k))) = 𝟙 _
      rw [C.map_id]
      exact pinnedMap_id _) (by
      funext x
      show mapPoint (cellsMap 1 (C.map (𝟙 k))) x = x
      rw [C.map_id]
      rfl)
  have key : ∀ (F : MarkMap (isMarked_label hC k) (isMarked_label hC k))
      (_ : MarkMapComposition.idMap (isMarked_label hC k) = F) (hF : F.pseudofunctor.obj o = o),
      BicatCoslice.map F.pseudofunctor hF = 𝟭 (BicatCoslice o) := by
    rintro F rfl hF
    exact MarkMapComposition.map_pseudofunctor_idMap hF
  exact key _ hid.symm ho

end FusionFieldTheory
