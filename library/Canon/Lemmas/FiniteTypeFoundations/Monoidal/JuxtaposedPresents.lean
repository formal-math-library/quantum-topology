/-
Diagrams side by side present juxtaposed surgery presentations.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedRelabel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorValue
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedLinking
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Presents
import Canon.Lemmas.Tangle.FramedExamples

/-!
# Diagrams of juxtaposed surgery presentations

When two diagrams present surgery presentations of two bottom-top tangles, the diagram of the two
side by side, its components numbered like those of the summands, presents a surgery presentation
of the juxtaposed tangle with the block diagonal linking matrix.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.renamed`: renamed diagrams present the same.
* `FiniteTypeFoundations.BottomTopTangle.IsJuxtaposition.exists_presents_beside`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A diagram with renamed components presents what the diagram presents. -/
theorem QTangleDecomposition.Presents.renamed {X Y : Type} {a c : ℕ} {D : QTangleDecomposition X}
    {e : X ≃ Fin a ⊕ Fin c} {L : FramedTangleB a c} (h : D.Presents e L) (r : X ≃ Y) :
    (D.renamed r).Presents (r.symm.trans e) L := by
  obtain ⟨T, T₁, hb, ⟨hcl, z, h1, h2, h3, h4, h5, h6, h7⟩, hr⟩ := h
  exact ⟨T, T₁, hb, ⟨fun y => hcl _, z, h1, h2, h3, h4, h5, h6,
    fun j => ⟨(h7 j).1, fun y => (h7 j).2 (r.symm y)⟩⟩, hr⟩

variable {g f h k c c' n : ℕ}

/-- A horizontal map of the cube, read in a box carried onto the cube and in the box of side two. -/
def boxChart (T : TangleB (g + f) n) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  φ (2 * p.1 / T.width - 1, 2 * p.2 / T.height - 1) + 1

theorem contDiff_boxChart (T : TangleB (g + f) n) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (boxChart T φ) :=
  (hφ.comp ((((contDiff_const.mul contDiff_fst).div_const _).sub contDiff_const).prodMk
    (((contDiff_const.mul contDiff_snd).div_const _).sub contDiff_const))).add contDiff_const

/-- The map between the boxes in coordinates. -/
theorem layerMap_boxChart (T : TangleB (g + f) n) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    layerMap (boxChart T φ) (fun z => 2 / T.height * z) p =
      Knot.coords3 (horizontalMap φ (boxToCube T p)) + (1, 0, 1) :=
  Prod.ext rfl (Prod.ext (add_zero _).symm
    (show 2 / T.height * p.2.2 = (2 * p.2.2 / T.height - 1) + 1 by ring))

/-- The differential of the map between the boxes in coordinates. -/
theorem layerVec_boxChart (T : TangleB (g + f) n) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p v : ℝ × ℝ × ℝ) :
    layerVec (boxChart T φ) (fun z => 2 / T.height * z) p v =
      Knot.coords3 (fderiv ℝ (horizontalMap φ) (boxToCube T p) (boxToCubeLinear T v)) := by
  have hγ : ContDiff ℝ ∞ fun s : ℝ => p + s • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd : deriv (fun s : ℝ => p + s • v) 0 = v :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).deriv.trans (one_smul ℝ v)
  have h1 := hasDerivAt_layerMap (contDiff_boxChart T hφ)
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z => 2 / T.height * z) hγ 0
  rw [hd] at h1
  simp only [layerMap_boxChart] at h1
  have h2 := ((contDiff_boxToCube_comp T hγ).differentiable (by simp) (0 : ℝ)).hasDerivAt
  rw [deriv_boxToCube_comp T hγ, hd] at h2
  have h3 := (Knot.coords3.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((contDiff_horizontalMap hφ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h2)).add_const ((1, 0, 1) : ℝ × ℝ × ℝ)
  simpa [boxLinear] using h1.unique h3

/-- A horizontal map that takes a tangle inside the cube gives an embedding of its box. -/
theorem isLayerEmbedding_boxChart (S : TangleB (g + f) n) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun t => φ (t, z)) x)
    (hmem : ∀ p ∈ S.carrier, boxChart S φ (p.1, p.2.2) ∈ Ioo 0 2) :
    IsLayerEmbedding S (boxChart S φ) (fun z => 2 / S.height * z) 2 2 := by
  have hw := S.width_pos
  have hh := S.height_pos
  refine ⟨two_pos, contDiff_boxChart S hφ, fun x z hz => ?_,
    TangleB.isIncrDiffeo_mul_left (div_pos two_pos hh), mul_zero _,
    div_mul_cancel₀ _ hh.ne', hmem⟩
  set z' := 2 * z / S.height - 1 with hz'
  have hmz : z' ∈ Icc (-1 : ℝ) 1 := by
    rw [hz', mem_Icc]
    have h1 : 0 ≤ 2 * z / S.height := div_nonneg (by linarith [hz.1]) hh.le
    have h2 : 2 * z / S.height ≤ 2 := (div_le_iff₀ hh).2 (by linarith [hz.2])
    constructor <;> linarith
  have h1 : HasDerivAt (fun t => 2 * t / S.width - 1) (2 * 1 / S.width) x :=
    (((hasDerivAt_id x).const_mul 2).div_const _).sub_const 1
  have h2 : HasDerivAt (fun t => φ (t, z')) (deriv (fun t => φ (t, z')) (2 * x / S.width - 1))
      (2 * x / S.width - 1) :=
    ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun t => boxChart S φ (t, z))
      (deriv (fun t => φ (t, z')) (2 * x / S.width - 1) * (2 * 1 / S.width)) x :=
    (HasDerivAt.comp (h₂ := fun t => φ (t, z')) x h2 h1).add_const 1
  rw [h3.deriv]
  exact mul_pos (hd _ _ hmz) (by positivity)

/-- The arcs of two tangles side by side, the top ones first. -/
def sideArcs (g f h k : ℕ) : Fin (g + f) ⊕ Fin (h + k) ≃ Fin ((g + h) + (f + k)) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv))

variable {S : FramedTangleB (g + f) c} {S' : FramedTangleB (h + k) c'} {φ φ' : ℝ × ℝ → ℝ}
  {S'' : FramedTangleB ((g + h) + (f + k)) (c + c')}

/-- The seam in the box of side two. -/
def boxSeam (g f h k : ℕ) (z : ℝ) : ℝ :=
  sideLeftCoord g f h k 1 (z - 1) + 1

namespace IsPlacedBeside

variable (P : IsPlacedBeside S S' φ φ' S'')
include P

theorem layerMap_mem_left {p : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier) :
    layerMap (boxChart S.toTangleB φ) (fun z => 2 / S.height * z) p ∈ S''.carrier := by
  rw [layerMap_boxChart]
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rw [← (P.arc_left a t).1]
    exact Or.inl (mem_iUnion.2 ⟨_, t, ht, rfl⟩)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    rw [← (P.circle_left j t).1]
    exact Or.inr (mem_iUnion.2 ⟨_, t, rfl⟩)

theorem layerMap_mem_right {p : ℝ × ℝ × ℝ} (hp : p ∈ S'.carrier) :
    layerMap (boxChart S'.toTangleB φ') (fun z => 2 / S'.height * z) p ∈ S''.carrier := by
  rw [layerMap_boxChart]
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rw [← (P.arc_right a t).1]
    exact Or.inl (mem_iUnion.2 ⟨_, t, ht, rfl⟩)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    rw [← (P.circle_right j t).1]
    exact Or.inr (mem_iUnion.2 ⟨_, t, rfl⟩)

theorem isLayerEmbedding_left :
    IsLayerEmbedding S.toTangleB (boxChart S.toTangleB φ) (fun z => 2 / S.height * z) 2 2 :=
  isLayerEmbedding_boxChart _ P.contDiff_left P.deriv_pos_left fun _ hp =>
    P.width_eq ▸ (S''.toTangleB.fst_mem_Ioo_of_mem_carrier (P.layerMap_mem_left hp) :)

theorem isLayerEmbedding_right :
    IsLayerEmbedding S'.toTangleB (boxChart S'.toTangleB φ') (fun z => 2 / S'.height * z) 2 2 :=
  isLayerEmbedding_boxChart _ P.contDiff_right P.deriv_pos_right fun _ hp =>
    P.width_eq ▸ (S''.toTangleB.fst_mem_Ioo_of_mem_carrier (P.layerMap_mem_right hp) :)

theorem boxChart_lt_seam {p : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier) :
    boxChart S.toTangleB φ (p.1, p.2.2) < boxSeam g f h k (2 / S.height * p.2.2) := by
  rw [boxSeam, show 2 / S.height * p.2.2 - 1 = 2 * p.2.2 / S.height - 1 by ring]
  exact add_lt_add_left (P.lt_seam p hp) 1

theorem seam_lt_boxChart {p : ℝ × ℝ × ℝ} (hp : p ∈ S'.carrier) :
    boxSeam g f h k (2 / S'.height * p.2.2) < boxChart S'.toTangleB φ' (p.1, p.2.2) := by
  rw [boxSeam, show 2 / S'.height * p.2.2 - 1 = 2 * p.2.2 / S'.height - 1 by ring]
  exact add_lt_add_left (P.seam_lt p hp) 1

theorem disjoint_images :
    Disjoint P.isLayerEmbedding_left.image.carrier P.isLayerEmbedding_right.image.carrier :=
  disjoint_image_of_seam (m := boxSeam g f h k) _ _ (fun _ hp => P.boxChart_lt_seam hp)
    fun _ hp => P.seam_lt_boxChart hp

/-- The placed tangle is the disjoint union of the two images. -/
theorem eq_disjointUnion :
    S'' = disjointUnion P.isLayerEmbedding_left.image P.isLayerEmbedding_right.image
      (sideArcs g f h k) finSumFinEquiv rfl rfl P.disjoint_images := by
  refine FramedTangleB.ext_of (TangleB.ext_of P.width_eq P.height_eq ?_ ?_) ?_ ?_
  all_goals intro i t
  all_goals first
    | (obtain ⟨x, rfl⟩ := (sideArcs g f h k).surjective i
       simp only [disjointUnion, Equiv.symm_apply_apply]
       rcases x with x | x <;> obtain ⟨(a | a), rfl⟩ := finSumFinEquiv.surjective x)
    | (obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
       simp only [disjointUnion, Equiv.symm_apply_apply]
       rcases x with x | x)
  all_goals
    simp only [sideArcs, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.symm_apply_apply, Equiv.sumSumSumComm_apply, Sum.elim_inl, Sum.elim_inr,
      IsLayerEmbedding.image, layerMap_boxChart, layerVec_boxChart _ P.contDiff_left,
      layerVec_boxChart _ P.contDiff_right]
  all_goals first
    | exact (P.circle_left _ _).1
    | exact (P.circle_left _ _).2
    | exact (P.circle_right _ _).1
    | exact (P.circle_right _ _).2
    | exact (P.arc_left (.inl _) _).1
    | exact (P.arc_left (.inr _) _).1
    | exact (P.arc_right (.inl _) _).1
    | exact (P.arc_right (.inr _) _).1
    | exact (P.arc_left (.inl _) _).2
    | exact (P.arc_left (.inr _) _).2
    | exact (P.arc_right (.inl _) _).2
    | exact (P.arc_right (.inr _) _).2

end IsPlacedBeside

namespace BottomTopTangle

variable {T : BottomTopTangle g f} {T' : BottomTopTangle h k}
  {R : BottomTopTangle (g + h) (f + k)} {ι : C(T.carrier, R.carrier)}
  {κ : C(T'.carrier, R.carrier)}

/-- **Diagrams side by side present juxtaposed surgery presentations.** -/
theorem IsJuxtaposition.exists_presents_beside (hJux : IsJuxtaposition T T' R ι κ)
    {M : Matrix (Fin c) (Fin c) ℤ} {M' : Matrix (Fin c') (Fin c') ℤ}
    (hS : IsSurgeryOn S T) (hS' : IsSurgeryOn S' T')
    (hM : IsCircleLinkingMatrix S M) (hM' : IsCircleLinkingMatrix S' M')
    {A : QTangleDecomposition (ArcIndex g f ⊕ Fin c)} {B : QTangleDecomposition (ArcIndex h k ⊕ Fin c')}
    {D : QTangleDecomposition ((ArcIndex g f ⊕ Fin c) ⊕ (ArcIndex h k ⊕ Fin c'))}
    (hA : A.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c))) S)
    (hB : B.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c'))) S')
    (hD : D.IsBeside A B) :
    ∃ S₃ : FramedTangleB ((g + h) + (f + k)) (c + c'), IsSurgeryOn S₃ R ∧
      IsCircleLinkingMatrix S₃
        ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv) ∧
      (D.renamed (sideComponents g f c h k c')).Presents
        (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (c + c')))) S₃ := by
  obtain ⟨S₃, φ, φ', hpres, P, hlink⟩ := hJux.exists_surgeryPresentation_linking hS hS' hM hM'
  refine ⟨S₃, hpres, hlink, ?_⟩
  have hp := (hD.presents hA hB (sideArcs g f h k) finSumFinEquiv P.isLayerEmbedding_left
    P.isLayerEmbedding_right (fun _ hp => P.boxChart_lt_seam hp)
    (fun _ hp => P.seam_lt_boxChart hp) P.disjoint_images).renamed (sideComponents g f c h k c')
  rw [← P.eq_disjointUnion] at hp
  refine Eq.mp ?_ hp
  refine congrArg (fun e => QTangleDecomposition.Presents _ e S₃) (Equiv.ext fun x => ?_)
  obtain ⟨((a | a) | a) | ((a | a) | a), rfl⟩ := (sideComponents g f c h k c').surjective x <;>
    simp [sideComponents, sideArcs, unionComponents, Equiv.sumSumSumComm]

end BottomTopTangle

end FiniteTypeFoundations

end
