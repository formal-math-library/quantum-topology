import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetCells

/-!
# Classes of 2-bordisms over arcs

Between framed 1-bordisms without circles a class of 2-bordisms with the oriented class of a
cylinder is invertible, and is the identity when source and target are equal: a representative on
the cylinder, read upside down, is an inverse up to a cylinder.

## Main results

* `CobordismLow.FramedTwoCell.eq_id_of_oriented`: over arcs the oriented class of a cylinder
  determines the identity.
* `CobordismLow.FramedTwoCell.isIso_of_oriented_eq_eqToHom`.
-/

open Set Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

namespace FramedTwoBordism

/-- A 2-bordism on the cylinder over its source, read upside down, is one from its target to its
source with the same orientation. -/
theorem exists_reverse (S : FramedTwoBordism M N)
    (hS : S.toSurface.orientation = M.toSurface.orientation) :
    ∃ T : FramedTwoBordism N M, T.toSurface.orientation = M.toSurface.orientation := by
  have hc : S.toSurface.carrier = M.toSurface.carrier :=
    congrArg Canon.SignedSubmanifold.carrier hS
  have hM := M.isHeightInvariant
  let flip : SurfaceSpace → SurfaceSpace := fun q ↦ (-q.1, q.2)
  have hflip : ∀ q, flip q ∈ M.toSurface.carrier ↔ q ∈ M.toSurface.carrier := fun q ↦
    (hM.mem_iff 0 (flip q)).trans (hM.mem_iff 0 q).symm
  let T : FramedSurface :=
    { carrier := M.toSurface.carrier
      frame := fun q ↦ S.toSurface.frame (flip q)
      isSubmanifold := M.toSurface.isSubmanifold
      contDiffOn_frame := S.toSurface.contDiffOn_frame.comp
        (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun q hq ↦ hc ▸ (hflip q).2 hq
      isTangentFrame := fun q hq ↦ by
        have h := (S.toSurface.isTangentFrame (flip q) (hc ▸ (hflip q).2 hq)).translate
          ((q.1 + q.1, (0, 0)) : SurfaceSpace)
        rw [hc] at h
        convert h using 1
        · exact Set.ext fun r ↦ (hM.mem_iff 0 r).trans
            ((hM.mem_iff 0 (r - (q.1 + q.1, (0, 0)))).trans
              (by simp [show ((0 : ℝ), (0 : Ambient)) = 0 from rfl])).symm
        · simp [flip, show ((0 : ℝ), (0 : Ambient)) = 0 from rfl]
      frame_eq_zero := fun q hq ↦
        S.toSurface.frame_eq_zero _ fun h ↦ hq ((hflip q).1 (hc ▸ h)) }
  have hor : T.orientation = M.toSurface.orientation :=
    orientation_eq rfl fun q hq ↦ by
      have h : S.toSurface.orientation.HasSign (flip q) (S.toSurface.frame (flip q)) 1 :=
        hasSign_frame (hc ▸ (hflip q).2 hq)
      rw [hS, hM.hasSign_iff 0] at h
      exact (hM.hasSign_iff 0).2 h
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨r, hr⟩ := S.exists_right
  have hcar : ∀ q, q ∈ T.carrier ↔ flip q ∈ S.toSurface.carrier := fun q ↦ by
    rw [hc]; exact (hflip q).symm
  refine ⟨⟨T, fun K hK ↦ M.isCompact_inter hK, ⟨-b, fun q hq ↦ ?_⟩, ⟨-a, fun q hq ↦ ?_⟩,
    ⟨δ, hδ, fun q hq ↦ ?_⟩, ⟨r, fun q hq ↦ ?_⟩⟩, hor⟩
  · have h := hb (flip q) (show b < -q.1 by linarith [show q.1 < -b from hq])
    exact ⟨((hcar q).trans h.1).trans ((N.isHeightInvariant.mem_iff 0 _).trans
      (N.isHeightInvariant.mem_iff 0 q).symm), h.2.trans
      ((N.isHeightInvariant.frame_eq 0 _).trans (N.isHeightInvariant.frame_eq 0 q).symm)⟩
  · have h := ha (flip q) (show -q.1 < a by linarith [show -a < q.1 from hq])
    exact ⟨((hcar q).trans h.1).trans ((hM.mem_iff 0 _).trans (hM.mem_iff 0 q).symm),
      h.2.trans ((hM.frame_eq 0 _).trans (hM.frame_eq 0 q).symm)⟩
  · have h := hl (flip q) hq
    exact ⟨(hcar q).trans h.1, h.2⟩
  · have h := hr (flip q) hq
    exact ⟨(hcar q).trans h.1, h.2⟩

end FramedTwoBordism

namespace FramedTwoCell

/-- A 2-bordism with the orientation of the cylinder on its source has as oriented class the
identification of the oriented bordisms. -/
theorem oriented_mk_eq_eqToHom {S : FramedTwoBordism M N} (h : M.oriented = N.oriented)
    (hS : S.toSurface.orientation = M.toSurface.orientation) :
    (mk S).oriented = eqToHom h := by
  suffices ∀ {A B : Canon.MooreBordism X.orientedPoints Y.orientedPoints} (e : A = B)
      (T : Canon.TwoBordism A B), T.toSubmanifold = A.toSubmanifold.cylinder →
        Canon.TwoCell.mk T = eqToHom e from
    this h S.oriented (hS.trans M.cylinder_oriented.symm)
  intro A B e T hT
  subst e
  exact congrArg Canon.TwoCell.mk (Canon.TwoBordism.ext hT)

/-- Over arcs a class with the oriented class of the cylinder is the identity. -/
theorem eq_id_of_oriented (hM : M.toSurface.ReachesEnds) (x : M ⟶ M)
    (h : FramedTwoCell.oriented x = 𝟙 M.oriented) : x = 𝟙 M := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  exact mk_eq_mk_iff.2 (FramedTwoBordism.isEquivalent_id_of_oriented hM S
    (Canon.TwoCell.mk_eq_mk_iff.1 h))

/-- Over arcs a class whose oriented class is an identification of oriented bordisms is
invertible. -/
theorem isIso_of_oriented_eq_eqToHom (hM : M.toSurface.ReachesEnds) (x : M ⟶ N)
    (h : M.oriented = N.oriented) (hx : FramedTwoCell.oriented x = eqToHom h) : IsIso x := by
  obtain ⟨S, rfl, hS⟩ := exists_rep_oriented x
    (T := (Canon.TwoBordism.id M.oriented).copy rfl h) (by
      rw [hx, Canon.TwoCell.mk_copy_comp]
      exact (Category.id_comp _).trans (Category.id_comp _))
  have hS' : S.toSurface.orientation = M.toSurface.orientation := by
    rw [← FramedTwoBordism.toSubmanifold_oriented, hS, Canon.TwoBordism.copy_toSubmanifold]
    exact M.cylinder_oriented
  obtain ⟨T, hT⟩ := S.exists_reverse hS'
  have hMN : M.toSurface.orientation = N.toSurface.orientation := by
    rw [← M.cylinder_oriented, ← N.cylinder_oriented, h]
  have hN : N.toSurface.ReachesEnds := fun p hp ↦ by
    have hc : N.toSurface.carrier = M.toSurface.carrier :=
      congrArg Canon.SignedSubmanifold.carrier hMN.symm
    simpa only [hc] using hM p (hc ▸ hp)
  have hT' : (mk T).oriented = eqToHom h.symm := oriented_mk_eq_eqToHom h.symm (hT.trans hMN)
  refine ⟨mk T, eq_id_of_oriented hM _ ?_, eq_id_of_oriented hN _ ?_⟩
  · change FramedTwoCell.oriented (vcomp (mk S) (mk T)) = _
    rw [oriented_vcomp, hx, hT', eqToHom_trans, eqToHom_refl]
  · change FramedTwoCell.oriented (vcomp (mk T) (mk S)) = _
    rw [oriented_vcomp, hx, hT', eqToHom_trans, eqToHom_refl]

end FramedTwoCell

end CobordismLow
