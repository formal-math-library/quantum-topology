/-
Rectilinear embeddings of unions of cubes among all framed embeddings.
-/
import Canon.Lemmas.FactorizationHomology.CubeDeformation.Hom

/-!
# Rectilinear embeddings are all embeddings up to homotopy

A framed embedding of one union of cubes in another shrinks and linearises to a rectilinear one,
through rectilinear ones when it is rectilinear.  So the rectilinear embeddings are a deformation
retract, up to homotopy, of all embeddings.

See more: Lurie, *Higher algebra*, Lemma 5.4.5.2.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_rectEmb`
-/

open Topology Set FactorizationHomology FactorizationHomology.CubeDeformation
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n k l : ℕ}

/-- An embedding with its small radii. -/
def smallRadii (e : CubeEmb n k l) : Small n k l :=
  toSmall (fun _ => ⟨1, mem_Ioi.2 one_pos⟩, e)

/-- The radii depend continuously on the embedding. -/
theorem continuous_smallRadii : Continuous (smallRadii : CubeEmb n k l → Small n k l) :=
  continuous_toSmall.comp (f := fun e : CubeEmb n k l =>
    ((fun _ => ⟨1, mem_Ioi.2 one_pos⟩ : Fin k → Ioi (0 : ℝ)), e))
    (continuous_const.prodMk continuous_id)

/-- **Rectilinear embeddings of unions of cubes are all of them up to homotopy.** -/
theorem exists_homotopyEquiv_rectEmb :
    ∃ E : ContinuousMap.HomotopyEquiv {e : CubeEmb n k l // e.IsRect} (CubeEmb n k l),
      ∀ e, E.toFun e = e.1 := by
  let S : C(I × CubeEmb n k l, CubeEmb n k l) :=
    ⟨fun q => shrunk (smallRadii q.2) q.1, continuous_shrunk.comp
      ((continuous_smallRadii.comp continuous_snd).prodMk continuous_fst)⟩
  let L : C(I × CubeEmb n k l, CubeEmb n k l) :=
    ⟨fun q => linearised (smallRadii q.2) (stageAt q.1), continuous_linearised.comp
      ((continuous_smallRadii.comp continuous_snd).prodMk
        (continuous_stageAt.comp continuous_fst))⟩
  let g : C(CubeEmb n k l, CubeEmb n k l) :=
    L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  let h : C(CubeEmb n k l, CubeEmb n k l) :=
    S.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  let A : ContinuousMap.Homotopy (ContinuousMap.id (CubeEmb n k l)) h :=
    { toContinuousMap := S
      map_zero_left := fun e => (shrunk_zero (smallRadii e)).trans rfl
      map_one_left := fun _ => rfl }
  let B : ContinuousMap.Homotopy h g :=
    { toContinuousMap := L
      map_zero_left := fun e => by
        change linearised (smallRadii e) (stageAt 0) = shrunk (smallRadii e) 1
        rw [stageAt_zero, shrunk_one]
      map_one_left := fun _ => rfl }
  let H := A.trans B
  have hH : ∀ t (e : CubeEmb n k l), e.IsRect → (H (t, e)).IsRect := fun t e he => by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact isRect_shrunk (q := smallRadii e) he _
    · exact isRect_linearised (q := smallRadii e) he _
  let i : C({e : CubeEmb n k l // e.IsRect}, CubeEmb n k l) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(CubeEmb n k l, {e : CubeEmb n k l // e.IsRect}) :=
    ⟨fun e => ⟨g e, isRect_linearised_of_eq_zero _ stageAt_one⟩, g.continuous.subtype_mk _⟩
  let K : ContinuousMap.Homotopy (ContinuousMap.id {e : CubeEmb n k l // e.IsRect}) (r.comp i) :=
    { toFun := fun q => ⟨H (q.1, q.2.1), hH q.1 q.2.1 q.2.2⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun e => Subtype.ext (H.apply_zero e.1)
      map_one_left := fun e => Subtype.ext (H.apply_one e.1) }
  exact ⟨⟨i, r, ⟨K.symm⟩, ⟨H.symm⟩⟩, fun _ => rfl⟩

end FieldTheoryResults.DefectTriple

end
