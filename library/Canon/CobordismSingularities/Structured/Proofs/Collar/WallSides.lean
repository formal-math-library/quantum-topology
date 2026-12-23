import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseSides
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPointCase
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallOrbits

/-!
# Wall classes over the sides of a clopen part of the base

Keeping the top stratum keeps the points of the base, so the gluing of the class configurations
for empty links over two subsets of the base gives that of the wall classes.  Hence over either
side of a clopen part of the base the orbits of walls and simplices over it model the wall classes
there, and those of families without points the families without points.

## Main results

* `CobordismSingularities.Collar.isLocal_homOfLE_of_retraction`: retracted inclusions.
* `CobordismSingularities.Collar.isLocal_classWallSub_cover`, `isLocal_classEmptySub_cover`.
* `CobordismSingularities.Collar.mapsInto_classWallOrbitMap`, `mapsInto_classEmptyOrbitMap`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Descent (orbitsOver valuesIn)

noncomputable section

namespace CobordismSingularities.Collar

/-- An inclusion is local when a map of the ambient diagram which fixes its members retracts
a local inclusion onto it. -/
theorem isLocal_homOfLE_of_retraction {N : ℕ} {F : Local.Diagram N} (keep : F ⟶ F)
    {A B A' B' : Local.Sub F} {hAB : A ≤ B} {hAB' : A' ≤ B'} (hA : A ≤ A') (hB : B ≤ B')
    (hkA : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} (z : (F.obj d).obj L),
      A'.Mem z → A.Mem ((keep.app d).app L z))
    (hkB : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} (z : (F.obj d).obj L),
      B'.Mem z → B.Mem ((keep.app d).app L z))
    (hfix : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} (z : (F.obj d).obj L),
      B.Mem z → (keep.app d).app L z = z)
    (h : Local.IsLocal (Local.Sub.homOfLE hAB')) : Local.IsLocal (Local.Sub.homOfLE hAB) := by
  let r := Local.Sub.lift (B'.ι ≫ keep) B fun z ↦ hkB z.1 z.2
  let r' := Local.Sub.lift (A'.ι ≫ keep) A fun z ↦ hkA z.1 z.2
  refine isLocal_of_retract
    { i := Arrow.homMk (Local.Sub.homOfLE hA) (Local.Sub.homOfLE hB) ((cancel_mono B'.ι).1 rfl)
      r := Arrow.homMk r' r ((cancel_mono B.ι).1 rfl)
      retract := Arrow.hom_ext _ _ ?_ ?_ } h
  · refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun L ↦ ?_))
    ext z
    exact Subtype.ext (hfix z.1 (hAB z.1 z.2))
  · refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun L ↦ ?_))
    ext z
    exact Subtype.ext (hfix z.1 z.2)

variable {n k : ℕ} (X : SingularityShape n (k + 1)) {P B : Type} [TopologicalSpace P]
  [TopologicalSpace B] [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] (π : C(P, B))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)

/-- The map out of the orbits of walls keeps the subsets of the base. -/
theorem mapsInto_classWallOrbitMap (T : Set B) :
    letI := wallModObj X
    haveI := wallIsModHom X
    Local.Sub.MapsInto (classWallOrbitMap X P) (orbitsOver (configWallSub X).toDiagram π (extSub T))
      (valuesIn (classPointBase π hπ) (classWallSub X P) T) := by
  let _ := wallModObj X
  have := wallIsModHom X
  rintro i l _ ⟨x, u, rfl, hu⟩
  exact fun p => hu _

/-- The map out of the orbits of families without points keeps the subsets of the base. -/
theorem mapsInto_classEmptyOrbitMap (T : Set B) :
    letI := wallEmptyModObj X
    haveI := wallEmptyIsModHom X
    Local.Sub.MapsInto (classEmptyOrbitMap X P)
      (orbitsOver (configEmptySub X).toDiagram π (extSub T))
      (valuesIn (classPointBase π hπ) (classEmptySub X P) T) := by
  let _ := wallEmptyModObj X
  have := wallEmptyIsModHom X
  rintro i l _ ⟨x, u, rfl, hu⟩
  exact fun p => hu _

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- What is kept of class configurations over a subset lies over it. -/
theorem mem_overBase_classWallSub_keep {T : Set B} {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (classType (unlinkedShape X) P)).obj d).obj L)
    (hz : (overBase (classPointBase π hπ) (classConfigSub (unlinkedShape X) P) T).Mem z) :
    (overBase (classPointBase π hπ) (classWallSub X P) T).Mem
      ((((topColouring (unlinkedShape X) P).keepDiagram 1).app d).app L z) :=
  ⟨mem_classWallSub_keep z hz.1, fun _ ↦ hz.2 _⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- **Wall classes glue over the base** when the class configurations for empty links do. -/
theorem isLocal_classWallSub_cover {U V T : Set B}
    (h : Local.IsLocal (Local.Sub.homOfLE (overBase_cover_le (classPointBase π hπ)
      (classConfigSub (unlinkedShape X) P) U V T))) :
    Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le (classPointBase π hπ) (classWallSub X P) U V T)) := by
  refine isLocal_homOfLE_of_retraction ((topColouring (unlinkedShape X) P).keepDiagram 1)
    ?_ ?_ ?_ ?_ (fun z hz ↦ ?_) h
  · exact fun _ _ z hz ↦ Or.imp (fun h ↦ ⟨classWallSub_le X P z h.1, h.2⟩)
      (fun h ↦ ⟨classWallSub_le X P z h.1, h.2⟩) hz
  · exact fun _ _ z hz ↦ ⟨classWallSub_le X P z hz.1, hz.2⟩
  · exact fun z hz ↦ Or.imp (mem_overBase_classWallSub_keep X π hπ z)
      (mem_overBase_classWallSub_keep X π hπ z) hz
  · exact mem_overBase_classWallSub_keep X π hπ
  · exact ((topColouring (unlinkedShape X) P).relabel_congr z _ _ _ fun β p hp ↦ by
      rw [Coproduct.Colouring.keepLabel, if_pos]
      exact if_neg (not_le.2 (hz.1.2 _))).trans ((topColouring (unlinkedShape X) P).relabel_id z)

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- Families without points lie over any subset. -/
theorem isLocal_classEmptySub_cover {U V T : Set B} :
    Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le (classPointBase π hπ) (classEmptySub X P) U V T)) := by
  have hge : overBase (classPointBase π hπ) (classEmptySub X P) T ≤
      Local.Sub.union (overBase (classPointBase π hπ) (classEmptySub X P) (U ∩ T))
        (overBase (classPointBase π hπ) (classEmptySub X P) (V ∩ T)) :=
    fun _ _ _ h ↦ Or.inl ⟨h.1, fun p ↦ (h.1 p).elim⟩
  have : IsIso (Local.Sub.homOfLE
      (overBase_cover_le (classPointBase π hπ) (classEmptySub X P) U V T)) :=
    ⟨Local.Sub.homOfLE hge, (cancel_mono (Local.Sub.union _ _).ι).1 rfl,
      (cancel_mono (overBase _ _ T).ι).1 rfl⟩
  exact Local.isLocal_of_isIso _

end CobordismSingularities.Collar
