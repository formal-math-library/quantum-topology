import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ElbowBand
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamClear
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamPrepare
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcClasses
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.SeamSplitOriented
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles

/-!
# Tubes are rotations followed by strips

A framed class between closed bordisms `M ≫ g` and `M' ≫ g` with connected seam whose oriented
class is an identification is, up to a rotation of the closed bordism below it, the whiskering of
a class between `M` and `M'` over an identification. So tubes between standard circles are
rotations followed by whiskered strips.

## Main results

* `CobordismLow.FramedTwoCell.exists_eq_rotation_comp_whiskerRight`.
* `CobordismLow.FramedModel.exists_eq_rotation_comp_strip`: tubes between standard circles.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {S S' : FramedSurface}

/-- The orientations of translates agree if the orientations do. -/
theorem orientation_translate_congr (h : S.orientation = S'.orientation) (a b : ℝ) :
    (S.translate a b).orientation = (S'.translate a b).orientation := by
  have key : ∀ (A : FramedSurface) (q : SurfaceSpace) (v : Fin 2 → SurfaceSpace) (s : ℤˣ),
      (A.translate a b).orientation.HasSign q v s ↔
        A.orientation.HasSign (q - (a, (b, 0))) v s := fun _ _ _ _ ↦ Iff.rfl
  refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ⟨?_, fun v s ↦ ?_⟩
  · change q - (a, ((b, 0) : ℝ × Ambient)) ∈ S.orientation.carrier ↔ _
    rw [h]
    rfl
  · rw [key, key, h]

end FramedSurface

open FramedSurface

/-- A height-invariant surface is not changed by moving it in height. -/
theorem FramedSurface.IsHeightInvariant.translate_height {A : FramedSurface}
    (hA : A.IsHeightInvariant) (c : ℝ) : A.translate c 0 = A := by
  refine FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ?_
  refine ⟨?_, ?_⟩
  · rw [mem_translate, sub_zero]
    exact (hA.mem_iff (q.1 - c) q).symm
  · rw [frame_translate, sub_zero]
    exact (hA.frame_eq (q.1 - c) q).symm

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N P : FramedBordism X Y} {S : FramedTwoBordism M N}
  {T : FramedTwoBordism N P} {W : FramedTwoBordism M P}

/-- A vertical composite of pieces with one height-invariant orientation has that orientation. -/
theorem IsVertComp.orientation_eq (h : IsVertComp S T W) {A : FramedSurface}
    (hA : A.IsHeightInvariant) (hS : S.toSurface.orientation = A.orientation)
    (hT : T.toSurface.orientation = A.orientation) :
    W.toSurface.orientation = A.orientation := by
  obtain ⟨c, k₁, k₂, hk, -, -, hWS, hWT⟩ := h
  refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases lt_or_ge q.1 k₂ with hq | hq
  · exact (hS ▸ hWS.orientation) q hq
  · have h' : (T.toSurface.translate c 0).orientation = A.orientation := by
      rw [orientation_translate_congr hT, hA.translate_height]
    exact (h' ▸ hWT.orientation) q (hk.trans_le hq)

end FramedTwoBordism

namespace FramedBordism

variable {X Y : FramedPoints}

/-- The rotation turns `k` times along every line of a band of times in which a height-invariant
surface is the cylinder. -/
theorem seamWinding_rotation (M : FramedBordism X Y) (hX : X.carrier = ∅) (hY : Y.carrier = ∅)
    (k : ℤ) {A : FramedSurface} {J : Set ℝ} (hA : A.IsHeightInvariant) (hJ : IsOpen J)
    (hMA : AgreeOn {q | q.2.1 ∈ J} M.toSurface A) :
    IsSeamBand A (M.rotation hX hY k).toSurface J 0 1 ∧
      ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
        seamWinding A (M.rotation hX hY k).toSurface 0 1 x = k := by
  have hw : M.IsIntegralWeight fun _ ↦ 1 := ⟨contDiff_const, fun _ _ ↦ ⟨1, by norm_num⟩⟩
  have he : (M.rotation hX hY k).toSurface = (M.partRotation hX hY hw k).toSurface := by
    have h1 : weightedTurn (fun _ ↦ (1 : ℝ)) k = rotationAngle k := funext fun _ ↦ one_mul _
    simp only [partRotation, rotation, toSurface_turning, h1]
  rw [he]
  simpa using M.seamWinding_partRotation hX hY hw k hA hJ hMA

end FramedBordism

namespace FramedTwoCell

open FramedTwoBordism FramedBordism

variable {X Y Z : FramedPoints}

/-- Over an identification of oriented bordisms with one connected seam, a class is a rotation
followed by a whiskered class over an identification. -/
theorem exists_eq_rotation_comp_whiskerRight (hX : X.carrier = ∅) (hZ : Z.carrier = ∅)
    {M M' : FramedBordism X Y} (hlen : M'.length = M.length) {g : FramedBordism Y Z}
    (hM : M.oriented = M'.oriented)
    (hconn : ∀ η > 0, IsPreconnected {x : ℝ × Ambient |
      ((0 : ℝ), x) ∈ (g.toSurface.translate 0 M.length).carrier ∧
        x.1 ∈ Ioi (M.length - η)})
    (x : M.comp g ⟶ M'.comp g) {h : (M.comp g).oriented = (M'.comp g).oriented}
    (hx : FramedTwoCell.oriented x = eqToHom h) :
    ∃ (k : ℤ) (j : M ⟶ M'), FramedTwoCell.oriented j = eqToHom hM ∧
      x = rotationHom hX hZ (M.comp g) k ≫ whiskerRight j g := by
  obtain ⟨U, rfl, hU⟩ := exists_rep_oriented x
    (T := (Canon.TwoBordism.id (M.comp g).oriented).copy rfl h) (by
      rw [hx, Canon.TwoCell.mk_copy_comp]
      exact (Category.id_comp _).trans (Category.id_comp _))
  have hUo : U.toSurface.orientation = (M.comp g).toSurface.orientation := by
    rw [← FramedTwoBordism.toSubmanifold_oriented, hU, Canon.TwoBordism.copy_toSubmanifold]
    exact (M.comp g).cylinder_oriented
  obtain ⟨δ, hδ, hbef, haft⟩ := M.exists_agreeOn_comp g
  obtain ⟨η', a, b, hη', hη'δ, hband⟩ :
      ∃ η' a b : ℝ, 0 < η' ∧ η' ≤ δ ∧
        IsSeamBand (g.toSurface.translate 0 M.length) U.toSurface (Ioi (M.length - η')) a b :=
    U.exists_isSeamBand_right hlen hδ fun q hq ↦
      ((hUo ▸ haft.orientation) q hq).1
  obtain ⟨k, W, a', b', hW, hWband, hW0⟩ :=
    U.exists_isVertComp_seamWinding_eq_zero hband (hconn η' hη')
      (fun k ↦ (M.comp g).rotation hX hZ k) fun k ↦
        ⟨0, 1, seamWinding_rotation _ hX hZ k (g.isHeightInvariant.translate _) isOpen_Ioi
          (haft.mono fun q (hq : M.length - η' < q.2.1) ↦
            show M.length - δ < q.2.1 by linarith)⟩
  have hWo : W.toSurface.orientation = (M.comp g).toSurface.orientation :=
    hW.orientation_eq (M.comp g).isHeightInvariant
      ((M.comp g).orientation_turningSurface (contDiff_rotationAngle k).contDiffOn) hUo
  obtain ⟨δ', hδ', -, hY⟩ := M.exists_collar
  let σ : Canon.TwoBordism M.oriented M'.oriented :=
    (Canon.TwoBordism.id M.oriented).copy rfl hM
  have hσ : σ.toSubmanifold = M.toSurface.orientation := by
    rw [Canon.TwoBordism.copy_toSubmanifold]
    exact M.cylinder_oriented
  have hexact : IsExactRight σ g W (min δ δ') := by
    refine ⟨lt_min hδ hδ', ?_, ?_, ?_⟩
    · rw [hσ, ← Y.orientation_sheet]
      exact hY.orientation.mono fun q (hq : M.length - min δ δ' < q.2.1) ↦
        show M.length - δ' < q.2.1 by linarith [min_le_right δ δ']
    · rw [hσ, hWo]
      exact hbef.orientation.mono fun q (hq : q.2.1 < M.length + min δ δ') ↦
        show q.2.1 < M.length + δ by linarith [min_le_left δ δ']
    · rw [hWo]
      exact haft.orientation.mono fun q (hq : M.length - min δ δ' < q.2.1) ↦
        show M.length - δ < q.2.1 by linarith [min_le_left δ δ']
  obtain ⟨S, U', hwh, heq, hS⟩ := hexact.exists_split hlen hη' hWband hW0
  refine ⟨-k, mk S, ?_, ?_⟩
  · rw [oriented_mk, hS, Canon.TwoCell.mk_copy_comp]
    exact (Category.id_comp _).trans (Category.id_comp _)
  · exact (congrArg (rotationHom hX hZ (M.comp g) (-k) ≫ ·) ((whiskerRight_mk hwh).trans
      (heq.trans (vcomp_mk hW).symm))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((rotationHom_add hX hZ (M.comp g) (-k) k).trans (by
          rw [neg_add_cancel, rotationHom_zero]))).trans (Category.id_comp _))) |>.symm

end FramedTwoCell

namespace FramedModel

open FramedTwoCell

/-- A tube between two standard circles is a rotation followed by a whiskered isomorphism of
states. -/
theorem exists_eq_rotation_comp_strip {m n : ℤ} (θ : circleTurn m ⟶ circleTurn n)
    {h : (circleTurn m).oriented = (circleTurn n).oriented}
    (hθ : FramedTwoCell.oriented θ = eqToHom h) :
    ∃ (k : ℤ) (j : stateTurn m ⟶ stateTurn n), IsIso j ∧
      FramedTwoCell.oriented j =
        eqToHom ((oriented_stateTurn m).trans (oriented_stateTurn n).symm) ∧
      θ = FramedBordism.rotationHom rfl rfl (circleTurn m) k ≫ whiskerRight j ev := by
  obtain ⟨k, j, hj, e⟩ := exists_eq_rotation_comp_whiskerRight rfl rfl (M := stateTurn m)
    (M' := stateTurn n) rfl ((oriented_stateTurn m).trans (oriented_stateTurn n).symm)
    (fun η hη ↦ isPreconnected_ev_after _ hη) θ hθ
  exact ⟨k, j, isIso_of_oriented_eq_eqToHom (reachesEnds_stateTurn m) j _ hj, hj, e⟩

end FramedModel

end CobordismLow
