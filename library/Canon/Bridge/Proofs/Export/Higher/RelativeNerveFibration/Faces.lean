import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration

/-!
# A simplex of the relative nerve as a family over the faces of the simplex

The older relative nerve records the components at the initial segments of the simplex.  Every
face, given by a monotone map, then has a component in the value at its last vertex, and these
components are compatible and agree with the recorded ones at the initial segments.

## Main results

* `Export.RelativeNerve.map_faceValue_comp`
* `Export.RelativeNerve.faceValue_pull`
* `Export.RelativeNerve.faceValue_initialSegment`
-/

open CategoryTheory Simplicial Opposite

universe w v u

namespace Export.RelativeNerve

open Canon.RelativeNerve (Simplex initialIncl initialRestrict initialSegment)

variable {C : Type u} [Category.{v} C] {F : C ⥤ SSet.{w}} {k l n : SimplexCategory}

/-- The component at a face, in the value at the last vertex of the face. -/
def faceValue (s : Simplex F n.len) (g : k ⟶ n) :
    (F.obj (s.base.obj (g.toOrderHom (Fin.last k.len)))).obj (op k) :=
  (F.obj _).map (initialRestrict g (Fin.last k.len)).op (s.fibre (g.toOrderHom (Fin.last k.len)))

/-- The components at the faces are compatible. -/
theorem map_faceValue_comp (s : Simplex F n.len) (h : l ⟶ k) (g : k ⟶ n)
    (hle : (h ≫ g).toOrderHom (Fin.last l.len) ≤ g.toOrderHom (Fin.last k.len)) :
    (F.map (s.base.map (homOfLE hle))).app _ (faceValue s (h ≫ g)) =
      (F.obj _).map h.op (faceValue s g) := by
  refine (NatTrans.naturality_apply (F.map (s.base.map (homOfLE hle))) _ _).trans ?_
  refine (congrArg _ (s.compat _ _ hle)).trans ?_
  refine ((F.obj _).map_comp_apply _ _ _).symm.trans ?_
  refine Eq.trans ?_ ((F.obj _).map_comp_apply _ _ _)
  exact congrArg (fun q ↦ (F.obj _).map q _) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

/-- The components at the faces of a restricted simplex are components of the simplex. -/
theorem faceValue_pull (s : Simplex F n.len) (u : l ⟶ n) (g : k ⟶ l) :
    faceValue (s.pull u) g = faceValue s (g ≫ u) :=
  ((F.obj _).map_comp_apply _ _ _).symm.trans (congrArg (fun q ↦ (F.obj _).map q _)
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))

/-- The component at an initial segment is the recorded one. -/
theorem faceValue_initialSegment {m : ℕ} (s : Simplex F m) (j : Fin (m + 1)) :
    faceValue (n := ⦋m⦌) s (initialSegment j) = s.fibre j :=
  Eq.trans (congrArg (fun q ↦ (F.obj (s.base.obj j)).map q (s.fibre j))
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))
    ((F.obj (s.base.obj j)).map_id_apply _ (s.fibre j))

end Export.RelativeNerve
