import Canon.Lemmas.CobordismLow.Transfer.Relabelling

/-!
# Values of relabellings

Bijections of framed points form a category, and the maps of the basic relabellings are the
bijections, the identities and the composites. A relabelling glued to the bijection of its
sources or of its targets is itself.

## Main definitions

* `CobordismLow.FramedBordism.Relabelling.idPoints`: a bijection relabels the identities.
-/

open Set

noncomputable section

namespace CobordismLow

open FramedPoints FramedSurface

variable {X X' X'' X''' Y Y' Y'' : FramedPoints}

namespace FramedPoints.Bijection

/-- The identity is a left unit of the composition of bijections. -/
theorem refl_trans (φ : X.Bijection X') : (Bijection.refl X).trans φ = φ :=
  ext fun _ ↦ rfl

/-- The identity is a right unit of the composition of bijections. -/
theorem trans_refl (φ : X.Bijection X') : φ.trans (Bijection.refl X') = φ :=
  ext fun _ ↦ rfl

/-- The composition of bijections is associative. -/
theorem trans_assoc (φ : X.Bijection X') (ψ : X'.Bijection X'') (χ : X''.Bijection X''') :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) :=
  ext fun _ ↦ rfl

end FramedPoints.Bijection

namespace FramedBordism.Relabelling

variable {e : X.Bijection X'} {e' : Y.Bijection Y'} {M : FramedBordism X Y}
  {N : FramedBordism X' Y'}

/-- A bijection relabels the identities. -/
def idPoints (e : X.Bijection X') :
    Relabelling e e (FramedBordism.id X) (FramedBordism.id X') :=
  ofPoints e 0 le_rfl

/-- The map of an identity relabelling. -/
theorem toFun_refl (M : FramedBordism X Y) (q : SurfaceSpace) :
    (Relabelling.refl M).toFun q = q :=
  rfl

/-- The map of a composite relabelling. -/
theorem toFun_trans {f : X'.Bijection X''} {f' : Y'.Bijection Y''} {P : FramedBordism X'' Y''}
    (r : Relabelling e e' M N) (s : Relabelling f f' N P) :
    (r.trans s).toFun = s.toFun ∘ r.toFun :=
  rfl

/-- The map of a bijection between identities. -/
theorem toFun_idPoints (e : X.Bijection X') (q : SurfaceSpace) :
    (idPoints e).toFun q = (q.1, (q.2.1, e.toFun q.2.2)) :=
  rfl

/-- A relabelling is itself after the bijection of its sources. -/
theorem idPoints_glue (r : Relabelling e e' M N) :
    EqOn ((idPoints e).glue r).toFun r.toFun ((FramedBordism.id X).comp M).toSurface.carrier := by
  intro q hq
  have hM : q ∈ M.toSurface.carrier := by rwa [FramedBordism.id_comp] at hq
  rcases le_or_gt q.2.1 0 with h | h
  · obtain ⟨δ, hδ, hr⟩ := r.exists_collar
    rw [toFun_glue_left _ _ (by simpa using h), toFun_idPoints]
    exact Prod.ext rfl (Prod.ext rfl ((hr q hM).1 (by linarith)).symm)
  · rw [toFun_glue_right _ _ (by simpa using h)]
    simp [toFun, overPlane]

/-- A relabelling is itself before the bijection of its targets. -/
theorem glue_idPoints (r : Relabelling e e' M N) :
    EqOn (r.glue (idPoints e')).toFun r.toFun (M.comp (FramedBordism.id Y)).toSurface.carrier := by
  intro q hq
  have hM : q ∈ M.toSurface.carrier := by rwa [FramedBordism.comp_id] at hq
  rcases le_or_gt q.2.1 M.length with h | h
  · exact toFun_glue_left _ _ h
  · obtain ⟨δ, hδ, hr⟩ := r.exists_collar
    rw [toFun_glue_right _ _ h]
    exact Prod.ext rfl (Prod.ext rfl ((hr q hM).2 (by linarith)).symm)

/-- The bijection of an identity relabels the identity trivially. -/
theorem idPoints_refl :
    EqOn (idPoints (Bijection.refl X)).toFun (Relabelling.refl (FramedBordism.id X)).toFun
      (FramedBordism.id X).toSurface.carrier := fun q _ ↦ by
  rw [toFun_idPoints, toFun_refl, Bijection.toFun_refl]

end FramedBordism.Relabelling

end CobordismLow
