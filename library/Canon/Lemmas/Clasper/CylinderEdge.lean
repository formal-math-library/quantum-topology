/-
The standard one-edge clasper in a thickened surface, for the trivial string link on two strings.
-/
import Canon.Lemmas.Clasper.SphereEdge
import Canon.Lemmas.Clasper.TurnLink
import Canon.Lemmas.Clasper.LeafEdge
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.BallChart
import Canon.Manifold.Orientation.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A tree clasper for a string link in a thickened surface

A thickened surface `S × [0, 1]` is a manifold with boundary, and a string link in it is made of
arcs that end on the boundary.  This file carries the standard clasper with one edge into the
interior of a thickened surface, as a simple strict tree clasper for the trivial string link on
two strings, and shows that it is tame there.

The model space `ℝ × ℂ` of the star charts is mapped to `S × [0, 1]` by
`(h, ζ) ↦ (e ζ, 1/2 + arctan h / π)`, where `e` is an orientation-preserving embedding of the
plane in the surface: the height `h` becomes the level in the open interval, and the two
vertical lines over the centres `0` and `26/5` of the disk-leaves become the interiors of the
strings over `e 0` and `e (26/5)`.

## Main definitions and results

* `Clasper.cylHeight`: the map `h ↦ 1/2 + arctan h / π` of the line into the interval.
* `Clasper.stdOrientationRealComplex_eq_prod`, `Clasper.preserves_id_model_prod`: the standard
  orientation of `ℝ × ℂ` is the product of the orientations of the line and of the plane.
* `Clasper.cylinderMap e`: the map of the model space into the thickened surface;
  `Clasper.contMDiff_cylinderMap`, `Clasper.injective_cylinderMap`,
  `Clasper.isEmbedding_cylinderMap`, `Clasper.cylinderMap_mem_interior`,
  `Clasper.preserves_cylinderMap`: it is a smooth embedding into the interior which preserves
  orientation, for the product orientation of the thickened surface.
* `Clasper.cylinderPoints e`, `Clasper.cylinderMap_mem_carrier_iff`: the two points `e 0` and
  `e (26/5)`, and the trivial string link over them, which the map pulls back to the two lines.
* `Clasper.cylinderClasper`: the image of a graph clasper for the two lines, a graph clasper for
  the trivial string link; it is a tree clasper, admissible, strict, simple or tame when the
  given clasper is.
* `Clasper.cylinderEdge`: the clasper with one edge for the trivial string link;
  `Clasper.cylinderEdge_spec`, `Clasper.exists_isSurgeryMap_cylinderEdge`: it is a simple strict
  tree clasper with two disk-leaves, one edge and no node, and it is tame.
* `Clasper.stdLeafEdge`: the edge from a leaf to a disk-leaf, for the two lines.
* `Clasper.preserves_neg_conj`: complex conjugation reverses the orientation of the plane.
* `Clasper.exists_planeEmbedding`: every point of an oriented surface without boundary is the
  image of the origin under a smooth embedding of the plane which preserves orientation.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The height -/

/-- The real number `1/2 + arctan h / π`, strictly between `0` and `1`. -/
def cylHeightReal (h : ℝ) : ℝ := 1 / 2 + Real.arctan h / Real.pi

theorem cylHeightReal_pos (h : ℝ) : 0 < cylHeightReal h := by
  have h1 := Real.neg_pi_div_two_lt_arctan h
  have hpi := Real.pi_pos
  have h2 : -(1 / 2) < Real.arctan h / Real.pi := by
    rw [lt_div_iff₀ hpi]
    linarith
  unfold cylHeightReal
  linarith

theorem cylHeightReal_lt_one (h : ℝ) : cylHeightReal h < 1 := by
  have h1 := Real.arctan_lt_pi_div_two h
  have hpi := Real.pi_pos
  have h2 : Real.arctan h / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]
    linarith
  unfold cylHeightReal
  linarith

theorem contDiff_cylHeightReal : ContDiff ℝ ∞ cylHeightReal :=
  contDiff_const.add (Real.contDiff_arctan.div_const _)

theorem hasDerivAt_cylHeightReal (h : ℝ) :
    HasDerivAt cylHeightReal (1 / (1 + h ^ 2) / Real.pi) h :=
  ((Real.hasDerivAt_arctan h).div_const Real.pi).const_add (1 / 2)

theorem strictMono_cylHeightReal : StrictMono cylHeightReal := fun a b hab => by
  have h1 : Real.arctan a / Real.pi < Real.arctan b / Real.pi :=
    div_lt_div_of_pos_right (Real.arctan_strictMono hab) Real.pi_pos
  unfold cylHeightReal
  linarith

/-- The height `h ↦ 1/2 + arctan h / π`, as a map of the line into the interval `[0, 1]`. -/
def cylHeight (h : ℝ) : unitInterval := projIcc (0 : ℝ) 1 zero_le_one (cylHeightReal h)

theorem coe_cylHeight (h : ℝ) : (cylHeight h : ℝ) = cylHeightReal h :=
  coe_projIcc_of_mem ⟨(cylHeightReal_pos h).le, (cylHeightReal_lt_one h).le⟩

/-- The height is a smooth map of the line into the interval. -/
theorem contMDiff_cylHeight : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ cylHeight :=
  (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
    contDiff_cylHeightReal.contMDiff
    (fun h => ⟨(cylHeightReal_pos h).le, (cylHeightReal_lt_one h).le⟩)

theorem strictMono_cylHeight : StrictMono cylHeight := fun a b hab => by
  rw [← Subtype.coe_lt_coe, coe_cylHeight, coe_cylHeight]
  exact strictMono_cylHeightReal hab

/-- The height is a topological embedding of the line into the interval. -/
theorem isEmbedding_cylHeight : Topology.IsEmbedding cylHeight :=
  strictMono_cylHeight.isEmbedding_of_ordConnected
    (isPreconnected_range contMDiff_cylHeight.continuous).ordConnected

/-- The height takes its values in the interior of the interval. -/
theorem cylHeight_mem_interior (h : ℝ) : cylHeight h ∈ (𝓡∂ 1).interior unitInterval := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff,
    coe_cylHeight]
  rintro (h0 | h1)
  · exact (cylHeightReal_pos h).ne' h0
  · exact (cylHeightReal_lt_one h).ne h1

/-- The height preserves orientation, from the line to the interval. -/
theorem preservesAt_cylHeight (h : ℝ) :
    Manifold.lineOrientation.PreservesAt (Manifold.Orientation.icc 0 1) cylHeight h := by
  have h1 : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation cylHeightReal h :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hasDerivAt_cylHeightReal h)
      (by positivity) _
  have h2 := Manifold.Orientation.preservesAt_projIcc (cylHeightReal_pos h)
    (cylHeightReal_lt_one h)
  have hmem : Icc (0 : ℝ) 1 ∈ nhds (cylHeightReal h) :=
    Icc_mem_nhds (cylHeightReal_pos h) (cylHeightReal_lt_one h)
  exact Manifold.Orientation.PreservesAt.comp h2 h1
    (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) _
      ⟨(cylHeightReal_pos h).le, (cylHeightReal_lt_one h).le⟩).contMDiffAt hmem).mdifferentiableAt
      (by simp))
    (contDiff_cylHeightReal.contMDiff.mdifferentiableAt (by simp))

/-! ### The orientation of the model space as a product -/

/-- The standard orientation of `ℝ × ℂ` is the product of the orientation of the line for which
`1` is positive and of the orientation of the plane for which `(1, i)` is a positive basis. -/
theorem stdOrientationRealComplex_eq_prod :
    Manifold3.stdOrientationRealComplex =
      _root_.Orientation.prod
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
        PlanarDomain.complexOrientation := by
  have hc : PlanarDomain.complexOrientation =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation := by
    unfold PlanarDomain.complexOrientation
    rw [Basis.orientation_reindex]
    rfl
  rw [hc, _root_.Orientation.prod_basis_orientation]
  unfold Manifold3.stdOrientationRealComplex
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ ℝ ℂ).surjective k
  rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
  have h : (finSumFinEquiv.trans (finCongr Manifold3.finrank_real_prod_complex.symm)).symm
      (_root_.Orientation.finSumFinrankEquiv ℝ ℝ ℂ s) =
      Sum.map (finCongr (finrank_self ℝ).symm).symm
        (finCongr Complex.finrank_real_complex.symm).symm s := by
    rw [Equiv.symm_apply_eq]
    rcases s with i | j
    · rfl
    · apply Fin.ext
      simp only [_root_.Orientation.finSumFinrankEquiv, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd, finrank_self,
        finCongr_symm, Sum.map_inr]
  rw [h]
  rcases s with i | j <;> simp [Basis.prod_apply]

/-- The identity of `ℝ × ℂ`, from the model space to the product of the line and the plane, is
differentiable with the identity as differential. -/
theorem hasMFDerivAt_id_model_prod (p : ℝ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (id : ℝ × ℂ → ℝ × ℂ) p
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hasMFDerivAt_id p

/-- The standard orientation of the model space `ℝ × ℂ` is the product of the orientations of
the line and of the plane: the identity carries the one to the other. -/
theorem preserves_id_model_prod :
    stdOr.Preserves (Manifold.lineOrientation.prod PlanarDomain.planeOrientation)
      (id : ℝ × ℂ → ℝ × ℂ) := by
  intro p
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos
    (rfl : stdOr.toFun p = Manifold3.stdOrientationRealComplex) ?_
    (hasMFDerivAt_id_model_prod p).mfderiv ?_
  · exact stdOrientationRealComplex_eq_prod.symm
  · have h : ((ContinuousLinearMap.id ℝ (ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.id := rfl
    rw [h, LinearMap.det_id]
    exact one_pos

/-- Complex conjugation reverses the orientation of the plane. -/
theorem preserves_neg_conj :
    PlanarDomain.planeOrientation.Preserves (-PlanarDomain.planeOrientation)
      (starRingEnd ℂ) := by
  intro z
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [mfderiv_eq_fderiv]
    exact Complex.conjCLE.fderiv
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg
    (rfl : PlanarDomain.planeOrientation.toFun z = PlanarDomain.complexOrientation) rfl hd ?_
  have hlin : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Complex.conjAe.toLinearEquiv.toLinearMap := rfl
  rw [hlin, Complex.det_conjAe]
  norm_num

/-- Every point of an oriented surface without boundary, modelled on an inner product space of
dimension two, is the image of the origin under a smooth embedding of the plane which preserves
orientation: a ball chart, composed with complex conjugation if it reverses orientation. -/
theorem exists_planeEmbedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) {S : Type*} [TopologicalSpace S]
    [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] (o : Manifold.Orientation 𝓘(ℝ, E) S) (x₀ : S) :
    ∃ e : ℂ → S, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ e ∧ Topology.IsEmbedding e ∧
      PlanarDomain.planeOrientation.Preserves o e ∧ e 0 = x₀ := by
  obtain ⟨i, hi, hiinj, hi0⟩ := Manifold.exists_ballChart (E := E) x₀
  let L : ℂ ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Complex.finrank_real_complex, hE])
  have hL : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ L :=
    L.toDiffeomorph.isLocalDiffeomorph
  have hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (starRingEnd ℂ) :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toDiffeomorph.isLocalDiffeomorph
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (i ∘ L) := fun z =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) S (hL z) (hi (L z))
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (i ∘ L) 0) :=
    ((h1 0).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hglob : ∀ o' : Manifold.Orientation 𝓘(ℝ, E) S,
      PlanarDomain.planeOrientation.PreservesAt o' (i ∘ L) 0 →
        PlanarDomain.planeOrientation.Preserves o' (i ∘ L) := fun o' h z =>
    h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun y _ => h1 y) (mem_univ 0) (mem_univ z)
  rcases Manifold.Orientation.preservesAt_or_neg PlanarDomain.planeOrientation o hbij with h | h
  · exact ⟨i ∘ L, h1.contMDiff,
      (h1.isLocalHomeomorph.isOpenEmbedding_of_injective (hiinj.comp L.injective)).isEmbedding,
      hglob o h, by simp [hi0]⟩
  · have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ((i ∘ L) ∘ starRingEnd ℂ) := fun z =>
      IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) S (hc z) (h1 (starRingEnd ℂ z))
    refine ⟨(i ∘ L) ∘ starRingEnd ℂ, h2.contMDiff,
      (h2.isLocalHomeomorph.isOpenEmbedding_of_injective
        ((hiinj.comp L.injective).comp (starRingEnd ℂ).injective)).isEmbedding,
      fun z => ?_, by simp [hi0]⟩
    have h3 : (-PlanarDomain.planeOrientation).PreservesAt o (i ∘ L) (starRingEnd ℂ z) := by
      have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hglob (-o) h (starRingEnd ℂ z))
      rwa [Manifold.Orientation.neg_neg] at this
    exact Manifold.Orientation.PreservesAt.comp h3 (preserves_neg_conj z)
      ((h1 _).mdifferentiableAt (by simp)) ((hc z).mdifferentiableAt (by simp))

/-! ### The map of the model space into a thickened surface -/

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The map `(h, ζ) ↦ (e ζ, 1/2 + arctan h / π)` of the model space `ℝ × ℂ` into the thickened
surface `S × [0, 1]`, for a map `e` of the plane into the surface `S`. -/
def cylinderMap {S : Type*} (e : ℂ → S) (p : ℝ × ℂ) : S × unitInterval := (e p.2, cylHeight p.1)

/-- The map of the model space into the thickened surface is smooth when `e` is. -/
theorem contMDiff_cylinderMap {e : ℂ → S} (he : ContMDiff 𝓘(ℝ, ℂ) I ∞ e) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (I.prod (𝓡∂ 1)) ∞ (cylinderMap e) :=
  (he.comp contDiff_snd.contMDiff).prodMk (contMDiff_cylHeight.comp contDiff_fst.contMDiff)

/-- The map of the model space into the thickened surface is injective when `e` is. -/
theorem injective_cylinderMap {S : Type*} {e : ℂ → S} (hinj : Function.Injective e) :
    Function.Injective (cylinderMap e) := fun _ _ h =>
  Prod.ext (strictMono_cylHeight.injective (congrArg Prod.snd h)) (hinj (congrArg Prod.fst h))

/-- The map of the model space into the thickened surface is a topological embedding when `e`
is. -/
theorem isEmbedding_cylinderMap {e : ℂ → S} (hemb : Topology.IsEmbedding e) :
    Topology.IsEmbedding (cylinderMap e) :=
  (hemb.prodMap isEmbedding_cylHeight).comp (Homeomorph.prodComm ℝ ℂ).isEmbedding

/-- The map of the model space into the thickened surface takes its values in the interior when
`e` does. -/
theorem cylinderMap_mem_interior {e : ℂ → S} (hint : ∀ ζ, e ζ ∈ I.interior S) (p : ℝ × ℂ) :
    cylinderMap e p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval) := by
  rw [ModelWithCorners.interior_prod]
  exact ⟨hint _, cylHeight_mem_interior _⟩

/-! ### The trivial string link over two points -/

/-- The two points `e 0` and `e (26/5)` of the surface, the images of the centres of the two
disk-leaves of the standard clasper with one edge. -/
def cylinderPoints {S : Type*} (e : ℂ → S) : Fin 2 → S := ![e 0, e (26 / 5)]

/-- The two points are distinct when `e` is injective. -/
theorem injective_cylinderPoints {S : Type*} {e : ℂ → S} (hinj : Function.Injective e) :
    Function.Injective (cylinderPoints e) := by
  have hne : e 0 ≠ e (26 / 5) := fun h => by
    have h0 := hinj h
    norm_num at h0
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hne
  · exact absurd hij hne.symm
  · rfl

/-- The map of the model space into the thickened surface pulls the trivial string link over
the two points `e 0` and `e (26/5)` back to the two vertical lines over `0` and `26/5`. -/
theorem cylinderMap_mem_carrier_iff [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]
    {e : ℂ → S} (hinj : Function.Injective e) (p : ℝ × ℂ) :
    cylinderMap e p ∈ (trivialStringLink (I := I) (cylinderPoints e)
      (injective_cylinderPoints hinj)).carrier ↔ p ∈ stdLines := by
  rw [Link.mem_carrier]
  constructor
  · rintro (⟨i, t, ht⟩ | ⟨j, -⟩)
    · rw [trivialStringLink_arc] at ht
      have h1 : cylinderPoints e i = e p.2 := congrArg Prod.fst ht
      fin_cases i
      · exact Or.inl (hinj h1).symm
      · exact Or.inr (hinj h1).symm
    · exact j.elim0
  · rintro (h | h)
    · refine Or.inl ⟨0, cylHeight p.1, ?_⟩
      rw [trivialStringLink_arc]
      show (e 0, cylHeight p.1) = (e p.2, cylHeight p.1)
      rw [h]
    · refine Or.inl ⟨1, cylHeight p.1, ?_⟩
      rw [trivialStringLink_arc]
      show (e (26 / 5), cylHeight p.1) = (e p.2, cylHeight p.1)
      rw [h]

/-- In the chart domain of a disk-leaf, the two lines are the vertical segment over the centre,
and so is their image under the half turn of the band. -/
theorem mem_stdLines_iff_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    (p ∈ stdLines ↔ p.2 = 0) ∧ (stdFlip false p ∈ stdLines ↔ p.2 = 0) := by
  have hne : p.2 ≠ 26 / 5 := by
    intro h
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3, -⟩
    · rw [h] at h2
      norm_num at h2
    · rw [h] at h3
      norm_num at h3
  refine ⟨⟨fun h => h.resolve_right hne, fun h => Or.inl h⟩, ?_⟩
  show stdFlip false p ∈ stdLines ↔ _
  rw [stdFlip_false]
  constructor
  · rintro (h | h)
    · exact absurd (sub_eq_zero.1 h).symm hne
    · simpa using h
  · intro h
    right
    simp [h]

variable [FiniteDimensional ℝ E] [IsManifold I 1 S]

/-- The map of the model space into the thickened surface preserves orientation, from the
standard orientation of `ℝ × ℂ` to the product orientation of the thickened surface, when `e`
preserves orientation. -/
theorem preserves_cylinderMap {o : Manifold.Orientation I S} {e : ℂ → S}
    (he : ContMDiff 𝓘(ℝ, ℂ) I ∞ e) (hor : PlanarDomain.planeOrientation.Preserves o e) :
    stdOr.Preserves (o.prod (Manifold.Orientation.icc 0 1)) (cylinderMap e) := by
  intro p
  have h1 := preserves_id_model_prod p
  have h2 : (Manifold.lineOrientation.prod PlanarDomain.planeOrientation).PreservesAt
      (PlanarDomain.planeOrientation.prod Manifold.lineOrientation) Prod.swap p :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _
      (by rw [finrank_self, Complex.finrank_real_complex]; decide) p
  have h3 : (PlanarDomain.planeOrientation.prod Manifold.lineOrientation).PreservesAt
      (o.prod (Manifold.Orientation.icc 0 1)) (Prod.map e cylHeight) (Prod.swap p) :=
    Manifold.Orientation.PreservesAt.prodMap (hor _) (preservesAt_cylHeight _)
      (he.mdifferentiableAt (by simp)) (contMDiff_cylHeight.mdifferentiableAt (by simp))
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (id : ℝ × ℂ → ℝ × ℂ) p :=
    (hasMFDerivAt_id_model_prod p).mdifferentiableAt
  have hd2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (Prod.swap : ℝ × ℂ → ℂ × ℝ) p :=
    ((hasMFDerivAt_snd p).prodMk (hasMFDerivAt_fst p)).mdifferentiableAt
  have hd3 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I.prod (𝓡∂ 1)) (Prod.map e cylHeight)
      (Prod.swap p) :=
    (he.prodMap contMDiff_cylHeight).mdifferentiableAt (by simp)
  have h12 := Manifold.Orientation.PreservesAt.comp h2 h1 hd2 hd1
  exact Manifold.Orientation.PreservesAt.comp (f := Prod.swap ∘ id) h3 h12 hd3
    (hd2.comp p hd1)

/-! ### Claspers for the trivial string link -/

variable [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]
  {o : Manifold.Orientation I S} {e : ℂ → S}
  (he : ContMDiff 𝓘(ℝ, ℂ) I ∞ e) (hemb : Topology.IsEmbedding e)
  (hor : PlanarDomain.planeOrientation.Preserves o e)

/-- The image in the thickened surface `S × [0, 1]` of a graph clasper for the two lines of the
model space: a graph clasper for the trivial string link over the two points `e 0` and
`e (26/5)`. -/
def cylinderClasper (G : GraphClasper stdOr stdLines) :
    GraphClasper (o.prod (Manifold.Orientation.icc 0 1))
      (trivialStringLink (I := I) (cylinderPoints e)
        (injective_cylinderPoints hemb.injective)).carrier :=
  G.map (o.prod (Manifold.Orientation.icc 0 1)) _ (cylinderMap e)
    (contMDiff_cylinderMap he) (injective_cylinderMap hemb.injective)
    (preserves_cylinderMap he hor)
    (cylinderMap_mem_interior fun ζ => by
      rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (cylinderMap_mem_carrier_iff hemb.injective)

variable {G : GraphClasper stdOr stdLines}

/-- The surface of the image of a graph clasper is the image of its surface. -/
theorem carrier_cylinderClasper :
    (cylinderClasper he hemb hor G).carrier = cylinderMap e '' G.carrier :=
  GraphClasper.carrier_map _ _ _ _ _ _

/-- The image of a graph clasper with a connected surface has a connected surface. -/
theorem isConnected_carrier_cylinderClasper (h : IsConnected G.carrier) :
    IsConnected (cylinderClasper he hemb hor G).carrier := by
  rw [carrier_cylinderClasper]
  exact h.image _ (contMDiff_cylinderMap he).continuous.continuousOn

/-- The image of a tree clasper is a tree clasper. -/
theorem isTree_cylinderClasper (h : G.IsTree) : (cylinderClasper he hemb hor G).IsTree :=
  h.map _ _ _ _ _ (isEmbedding_cylinderMap hemb)

/-- The image of an admissible graph clasper is admissible. -/
theorem isAdmissible_cylinderClasper (h : G.IsAdmissible) :
    (cylinderClasper he hemb hor G).IsAdmissible :=
  h.map _ _ _ _ _

/-- The image of a strict graph clasper is strict. -/
theorem isStrict_cylinderClasper (h : G.IsStrict) : (cylinderClasper he hemb hor G).IsStrict :=
  h.map _ _ _ _ _

/-- The image of a simple graph clasper for the two lines is simple for the trivial string
link. -/
theorem isSimple_cylinderClasper (h : G.IsSimple) : (cylinderClasper he hemb hor G).IsSimple :=
  h.map _ _ _ _ _

/-- The image of a tame graph clasper is tame: a surgery map, which moves only a compact subset
of the model space, extends by the identity to the thickened surface. -/
theorem exists_isSurgeryMap_cylinderClasper {f : ℝ × ℂ → ℝ × ℂ} (hf : G.IsSurgeryMap f) :
    ∃ f' : S × unitInterval → S × unitInterval,
      (cylinderClasper he hemb hor G).IsSurgeryMap f' :=
  ⟨_, hf.map _ _ _ _ _⟩

/-- The clasper with one edge in the thickened surface `S × [0, 1]`, for the trivial string link
over the two points `e 0` and `e (26/5)`: the image of the standard clasper with one edge, whose
two disk-leaves are crossed by one string each. -/
def cylinderEdge : GraphClasper (o.prod (Manifold.Orientation.icc 0 1))
    (trivialStringLink (I := I) (cylinderPoints e)
      (injective_cylinderPoints hemb.injective)).carrier :=
  cylinderClasper he hemb hor stdTree

/-- The clasper with one edge in the thickened surface is a simple strict tree clasper for the
trivial string link on two strings, with two disk-leaves, one edge and no node. -/
theorem cylinderEdge_spec :
    (cylinderEdge he hemb hor).IsTree ∧ (cylinderEdge he hemb hor).IsStrict ∧
      (cylinderEdge he hemb hor).IsSimple ∧ (cylinderEdge he hemb hor).numDiskLeaves = 2 ∧
      (cylinderEdge he hemb hor).numEdges = 1 ∧ (cylinderEdge he hemb hor).numNodes = 0 := by
  have h0 : ∀ p ∈ diskLeafDomain, p ∈ stdLines ↔ p.2 = 0 := fun p hp =>
    (mem_stdLines_iff_of_mem_diskLeafDomain hp).1
  have h1 : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ stdLines ↔ p.2 = 0 := fun p hp =>
    (mem_stdLines_iff_of_mem_diskLeafDomain hp).2
  exact ⟨isTree_cylinderClasper he hemb hor (isTree_edgeTree _ _),
    isStrict_cylinderClasper he hemb hor (isStrict_edgeTree _ _),
    isSimple_cylinderClasper he hemb hor (isSimple_edgeTree h0 h1), rfl, rfl, rfl⟩

/-- The clasper with one edge in the thickened surface is tame: the surgery map of the clasp,
which moves only a compact subset of the model space, extends by the identity to the thickened
surface. -/
theorem exists_isSurgeryMap_cylinderEdge :
    ∃ f : S × unitInterval → S × unitInterval, (cylinderEdge he hemb hor).IsSurgeryMap f := by
  obtain ⟨f, hf, -⟩ := exists_isSurgeryMap_edgeTree stdLines exChart_mem_stdLines
  exact exists_isSurgeryMap_cylinderClasper he hemb hor hf

end Cylinder

/-! ### The edge from a leaf to a disk-leaf, for the two lines -/

/-- The edge from a leaf to a disk-leaf as a graph clasper for the two lines of the model space:
the line over `0` runs through the hole of the leaf, without meeting its chart, and the line
over `26/5` runs once through the disk-leaf. -/
def stdLeafEdge : GraphClasper stdOr stdLines :=
  leafEdge stdLines
    (fun p hp h => by
      have h0 := (mem_stdLines_iff_of_mem_diskLeafDomain hp.1).1.1 h
      have h2 : (2 : ℝ) / 5 < ‖p.2‖ := hp.2
      rw [h0, norm_zero] at h2
      norm_num at h2)
    ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => by
      rw [Finset.mem_singleton]
      exact (mem_stdLines_iff_of_mem_diskLeafDomain hp).2⟩

/-- The edge from a leaf to a disk-leaf for the two lines is admissible and connected, with one
leaf, one disk-leaf and no node, and the surgery map of the clasp realises surgery on it. -/
theorem stdLeafEdge_spec :
    stdLeafEdge.IsAdmissible ∧ IsConnected stdLeafEdge.carrier ∧ stdLeafEdge.numLeaves = 1 ∧
      stdLeafEdge.numDiskLeaves = 1 ∧ stdLeafEdge.numNodes = 0 ∧
      stdLeafEdge.IsSurgeryMap claspSurgery :=
  ⟨isAdmissible_leafEdge, isConnected_leafEdge_carrier, rfl, rfl, rfl,
    isSurgeryMap_leafEdge_claspSurgery _ _ _⟩

end Clasper
