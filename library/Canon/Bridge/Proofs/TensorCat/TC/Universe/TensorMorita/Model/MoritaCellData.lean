import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellComposition
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellEquivalence
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellObject
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellProductHom
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellTriangle

/-!
# The cells of finite tensor categories in the diagram of strings

Over a perfect field the strings of collages of finite tensor categories, bimodule categories,
bimodule functors and their composites and products have all properties asked of cell data.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

/-- The cell data of finite tensor categories in their diagram of strings. -/
def moritaCellData (k : Type w) [Field k] [PerfectField k] :
    TensorMoritaCellData k (moritaStrings k) where
  obj S := S.moritaObj
  bimodule M := M.moritaEdge
  bimodule_source M := M.moritaEdge_source
  bimodule_target M := M.moritaEdge_target
  functor M N := M.moritaFunctor N
  functor_source F := FiniteBimoduleCat.moritaFunctor_source _ _ F
  functor_target F := FiniteBimoduleCat.moritaFunctor_target _ _ F
  functor_left F := FiniteBimoduleCat.moritaFunctor_left _ _ F
  functor_right F := FiniteBimoduleCat.moritaFunctor_right _ _ F
  functor_fixesEnds η := FiniteBimoduleCat.moritaFunctor_fixesEnds _ _ η
  exists_obj x := moritaStrings.exists_obj x
  exists_unit u := moritaStrings.exists_unit u
  exists_bimodule x h₁ h₀ := moritaStrings.exists_bimodule x h₁ h₀
  exists_functor x h₁ h₀ hl hr := FiniteBimoduleCat.exists_moritaFunctor_iso x h₁ h₀ hl hr
  map_bijective F G := FiniteBimoduleCat.moritaFunctor_map_bijective F G
  isInvertibleString_iff F := FiniteBimoduleCat.isInvertibleString_moritaFunctor_iff F
  exists_iso_identity M := M.exists_moritaFunctor_id_iso
  exists_regular S := moritaStrings.exists_regular S
  comp {_ _ M N R} F G := M.moritaComp N R F G
  comp_faces {_ _ M N R} F G := M.moritaComp_faces N R F G
  comp_assoc {_ _ M N R R'} F G H := M.moritaAssoc_faces N R R' F G H
  exists_whisker {_ _ M N R _ _ _ _} η θ ζ h := M.exists_moritaWhisker N R η θ ζ h
  bimoduleComp B hB := B.moritaTriangle hB
  bimoduleComp_faces B hB := B.moritaTriangle_faces hB
  horizontal h := h.moritaSquare
  horizontal_faces h := h.moritaSquare_faces
  exists_horizontal_hom h h₁ _ _ _ ht := h.exists_moritaSquare_hom h₁ ht
  objProd e := e.moritaPair
  objProd_faces e := ⟨e.moritaPair_fst, e.moritaPair_snd, e.moritaPair_mul⟩
  bimoduleProd e := e.moritaPair
  bimoduleProd_faces e :=
    ⟨e.moritaPair_fst, e.moritaPair_snd, e.moritaPair_mul, e.moritaPair_source, e.moritaPair_target⟩
  functorProd h := h.moritaPair
  functorProd_faces h :=
    ⟨h.moritaPair_fst, h.moritaPair_snd, h.moritaPair_mul, h.moritaPair_source,
      h.moritaPair_target, h.moritaPair_left, h.moritaPair_right⟩
  exists_prod_hom h h' _ _ _ hz :=
    ⟨h.moritaPairMap h' hz, h.moritaPairMap_fst h' hz, h.moritaPairMap_snd h' hz,
      h.moritaPairMap_mul h' hz, h.moritaPairMap_fixesEnds h' hz⟩
end Canon

end
