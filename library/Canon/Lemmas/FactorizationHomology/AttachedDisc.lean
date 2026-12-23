import Canon.FactorizationHomology.CollarCells

/-!
# The disc attached along a marked interval

* `FactorizationHomology.Mfld2Op.exists_path_attachHom`: the attaching morphism embeds the disc next
  to the marked interval and moves the surface by an isotopy.
-/

universe u

open CategoryTheory

namespace FactorizationHomology.Mfld2Op

open IncreasingMap Surface

/-- **The disc attached along a marked interval.** The attaching morphism consists of an embedding
of the surface in itself that is isotopic to the identity and of an embedding of the disc onto the
part of the collar next to the marked interval. -/
theorem exists_path_attachHom {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    ∃ (f : S ⟶ S) (g : Surface.plane.{u} false ⟶ S), (attachHom c hc).1 (0 : Fin 2) = .inr ⟨0, f⟩ ∧
      (attachHom c hc).1 (1 : Fin 2) = .inr ⟨0, g⟩ ∧ Nonempty (Path f (𝟙 S)) ∧
        Set.range (Hom.toContinuousMap g) =
          Hom.toContinuousMap c '' {p | 2 < ModelDisk.toPlane p 0} := by
  have h t := fixesNonpos_id.mix fixesNonpos_squeeze t
  refine ⟨_, _, rfl, rfl, ⟨.symm ⟨⟨fun t => push c hc (mix t .id squeeze) (h t),
    continuous_push c hc _ h (continuous_mix _ _)⟩, ?_,
      push_congr c hc (mix_one _ _) (h 1) fixesNonpos_squeeze⟩⟩, ?_⟩
  · exact (push_congr c hc (mix_zero _ _) (h 0) _).trans (push_id c hc)
  refine (Set.range_comp (Hom.toContinuousMap c)
    (Hom.toContinuousMap (planeProd beyond .id))).trans (congrArg _ (Set.ext fun p => ?_))
  refine ⟨fun ⟨q, hq⟩ => hq ▸ two_lt_beyond _, fun h => ⟨ModelDisk.ofPlane
    !₂[Real.log (ModelDisk.toPlane p 0 - 2), ModelDisk.toPlane p 1],
      (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane
        ((toPlane_forget_map_planeProd beyond .id _).trans (PiLp.ext fun i => ?_))).trans
          (ModelDisk.ofPlane_toPlane p))⟩⟩
  fin_cases i
  · exact (congrArg (· + (2 : ℝ)) (Real.exp_log (sub_pos.2 h))).trans (sub_add_cancel _ _)
  · rfl

end FactorizationHomology.Mfld2Op
