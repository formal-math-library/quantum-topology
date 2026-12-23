import Canon.CobordismLow.Structured.Proofs.One.Circles.Local

/-!
# Compact pieces can be left out of framed bordisms

Framings are fields of one vector, so the continuous framed bordisms are the bordisms with fields
of this kind; hence the bordisms without compact pieces include locally in all of them.

## Main results

* `CobordismLow.DimensionOne.isLocal_openBordι`: compact pieces can be left out.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism

namespace CobordismLow.DimensionOne

open Local

/-- The bordisms without compact pieces as a subdiagram of the continuous bordisms. -/
noncomputable def openBordSub : Sub contBord where
  set := openPart
  map_mem := fun {_ _} u {_} _ h ↦ map_mem_openPart u h

/-- Continuous framed bordisms are the bordisms with fields of one vector. -/
noncomputable def framesFieldIso : contBord ≅ fieldBord (frameType 1 1) :=
  have := isIso_ofFraming 1
  Functor.uncurry.mapIso (Functor.isoWhiskerLeft Bridge.toCanonGamma
    (Functor.curry.mapIso (asIso (ofFraming 1))))

/-- A family and its image with fields have the same underlying family. -/
theorem fst_framesFieldIso_inv {d : Index} {L : SimplexCategoryᵒᵖ}
    (y : ((fieldBord (frameType 1 1)).obj d).obj L) :
    ((framesFieldIso.inv.app d).app L y).1 = y.1 :=
  congrArg (fun t : fieldBord (frameType 1 1) ⟶ fieldBord (frameType 1 1) =>
    ((t.app d).app L y).1) framesFieldIso.inv_hom_id

/-- The bordisms without compact pieces correspond. -/
noncomputable def openFramesFieldIso : openBord ≅ openFieldBord (frameType 1 1) where
  hom := Local.Sub.lift (openBordι ≫ framesFieldIso.hom) _ fun σ => σ.2
  inv := Sub.lift (openFieldι _ ≫ framesFieldIso.inv) openBordSub fun {_ _} y =>
    (congrArg HasNoCompactPiece (fst_framesFieldIso_inv y.1)).mpr y.2
  hom_inv_id := by
    ext d L x
    exact Subtype.ext (congrArg (fun t : contBord ⟶ contBord => (t.app d).app L x.1)
      framesFieldIso.hom_inv_id)
  inv_hom_id := by
    ext d L y
    exact Subtype.ext (congrArg
      (fun t : fieldBord (frameType 1 1) ⟶ fieldBord (frameType 1 1) => (t.app d).app L y.1)
      framesFieldIso.inv_hom_id)

/-- The bordisms without compact pieces are local in the continuous bordisms. -/
theorem isLocal_openBordι : IsLocal openBordι := by
  refine IsLocal.of_comp_right (β := framesFieldIso.hom) (isLocal_of_isIso _) ?_
  have e : openFramesFieldIso.hom ≫ openFieldι _ = openBordι ≫ framesFieldIso.hom :=
    Local.Sub.lift_ι (openBordι ≫ framesFieldIso.hom) (openFieldSub (frameType 1 1)) fun σ => σ.2
  rw [← e]
  exact (isLocal_of_isIso openFramesFieldIso.hom).comp (FieldCuts.isLocal_openFieldι _)

end CobordismLow.DimensionOne
