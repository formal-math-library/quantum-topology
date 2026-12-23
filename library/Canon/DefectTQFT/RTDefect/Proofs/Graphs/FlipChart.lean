/-
The bands over the circles in a cylinder, read in space.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.Lemmas.CGP.CylinderEndFigure
import Canon.Lemmas.DefectTQFT.Manifold.CurveLift
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Surface.TorusOrientation
import Canon.RibbonGraph.InManifold

/-!
# The bands over the circles in a cylinder

Over each circle of a model of a surface the cylinder contains the product of the interval with
the annulus.  Its points are read from space: the height, the angle and the depth across the
circle.  Curves at the depth `0` are framed across the circle.

## Main definitions

* `FieldTheoryResults.RTDefect.bandPoint`: the point of a height, an angle and a depth.
* `FieldTheoryResults.RTDefect.bandFrame`: the vector across a circle.

## Main results

* `FieldTheoryResults.RTDefect.preservesAt_bandPoint`: space is read with its orientation.
* `FieldTheoryResults.RTDefect.contMDiffOn_bandFrame`, `FieldTheoryResults.RTDefect.linearIndependent_bandFrame`.
-/

open Set Function Filter Topology Manifold Module CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT.RTDefect
open CGP (cylinderPoint cylinderProj)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (P : CircleModel θ S)
  (a : Fin P.count)

/-- The point of the cylinder of a height over the point of an annulus of an angle and a depth. -/
def bandPoint (p : ℝ × ℝ × ℝ) : (BordismB.cylinder S.surface).carrier :=
  cylinderPoint S.surface p.1 (P.annulus a (Circle.exp p.2.1, p.2.2))

/-- The vector across the circle. -/
def bandFrame (t φ : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => bandPoint P a (t, φ, r)) 0 (1 : ℝ)

/-- The angle and the depth as a point of the annulus. -/
theorem contMDiff_bandArg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞
    fun p : ℝ × ℝ × ℝ => P.annulus a (Circle.exp p.2.1, p.2.2) :=
  (P.isLocalDiffeomorph a).contMDiff.comp
    ((contMDiff_circleExp.comp (contDiff_fst.comp contDiff_snd).contMDiff).prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff)

/-- Between the ends the band is smooth. -/
theorem contMDiffAt_bandPoint {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (bandPoint P a) p :=
  ((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).comp p
      (contDiff_fst.contMDiff.contMDiffAt.prodMk (contMDiff_bandArg P a).contMDiffAt)

/-- Space is the line followed by the plane. -/
theorem preservesAt_space_prod (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (lineOrientation.prod (lineOrientation.prod lineOrientation))
      (fun q : ℝ × ℝ × ℝ => q) p ∧
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      (fun q : ℝ × ℝ × ℝ => q) p
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) := by
  set X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set Y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hd := (X.hasFDerivAt (x := p)).hasMFDerivAt.prodMk
    ((Y.hasFDerivAt (x := p)).hasMFDerivAt.prodMk (Z.hasFDerivAt (x := p)).hasMFDerivAt)
  refine ⟨?_, hd⟩
  have h1 : finrank ℝ (ℝ × ℝ) = 2 := by simp [finrank_prod]
  have h3 : 1 + 2 = finrank ℝ (ℝ × (ℝ × ℝ)) := by simp [finrank_prod]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 1 + 2) RibbonGraphB.finrank_space
    h3.symm (Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (((Basis.singleton (Fin 1) ℝ).prod (Basis.finTwoProd ℝ)).reindex finSumFinEquiv) rfl ?_ ?_
  · have h2 : Orientation.prod ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation =
        ((Basis.finTwoProd ℝ).reindex (finCongr h1.symm)).orientation :=
      _root_.Orientation.prod_singleton_orientation (R := ℝ)
    refine Eq.trans ?_ (Orientation.prod_reindex_orientation (finrank_self ℝ) h1
      (Basis.singleton (Fin 1) ℝ) (Basis.finTwoProd ℝ) h3)
    exact congrArg (fun o : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) =>
      Orientation.prod ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation o) h2
  · have e0 : finSumFinEquiv.symm (0 : Fin (1 + 2)) = (Sum.inl 0 : Fin 1 ⊕ Fin 2) := by decide
    have e1 : finSumFinEquiv.symm (1 : Fin (1 + 2)) = (Sum.inr 0 : Fin 1 ⊕ Fin 2) := by decide
    have e2 : finSumFinEquiv.symm (2 : Fin (1 + 2)) = (Sum.inr 1 : Fin 1 ⊕ Fin 2) := by decide
    have key : 0 < (((Basis.singleton (Fin 1) ℝ).prod (Basis.finTwoProd ℝ)).reindex
        finSumFinEquiv).det fun i => X.prod (Y.prod Z)
          (Basis.ofEquivFun RibbonGraphB.spaceCoord i) := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, X, Y, Z, e0, e1, e2, RibbonGraphB.spaceCoord,
        Basis.coe_ofEquivFun]
    exact key.trans_eq (congrArg _ (funext fun i => (DFunLike.congr_fun hd.mfderiv _).symm))

/-- The band keeps the orientation of space. -/
theorem preservesAt_bandPoint {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (BordismB.cylinder S.surface).orientation (bandPoint P a) p := by
  obtain ⟨hσ, hσd⟩ := preservesAt_space_prod p
  set F := S.surface
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.2.1 :=
    contMDiff_circleExp.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  set m : ℝ × ℝ → Circle × ℝ := Prod.map Circle.exp id
  have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) m p.2 :=
    hexp.prodMap mdifferentiableAt_id
  have hA : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (P.annulus a) (m p.2) :=
    (P.isLocalDiffeomorph a).contMDiff.mdifferentiableAt (by simp)
  have hdisc : (lineOrientation.prod lineOrientation).PreservesAt F.orientation
      (P.annulus a ∘ m) p.2 :=
    Manifold.Orientation.PreservesAt.comp (f := m) (P.preserves a _)
      (Manifold.Orientation.PreservesAt.prodMap (Surface.preserves_circleExp p.2.1)
        (Manifold.Orientation.preservesAt_id _ _) hexp mdifferentiableAt_id) hA hm
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) p.1 :=
    ((contMDiffOn_projIcc (n := ∞) p.1 (Ioo_subset_Icc_self hp)).contMDiffAt
      (Icc_mem_nhds hp.1 hp.2)).mdifferentiableAt (by simp)
  have h2 : (lineOrientation.prod (lineOrientation.prod lineOrientation)).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod F.orientation)
      (Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) (P.annulus a ∘ m)) p :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_projIcc hp.1 hp.2)
      hdisc hproj (hA.comp p.2 hm)
  have h2d := hproj.prodMap (hA.comp p.2 hm)
  exact Manifold.Orientation.PreservesAt.comp
    (f := Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) (P.annulus a ∘ m) ∘ fun q => q)
    (preserves_cylinderDiffeomorph_symm F _) (h2.comp hσ h2d hσd.mdifferentiableAt)
    ((cylinderDiffeomorph F).symm.contMDiff.mdifferentiableAt (by simp))
    (h2d.comp p hσd.mdifferentiableAt)

/-- The band is an immersion between the ends. -/
theorem bijective_mfderiv_bandPoint {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a) p) := by
  obtain ⟨A, hA, -⟩ := preservesAt_bandPoint P a hp
  exact ⟨fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm)),
    fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩⟩

/-- The band lies inside between the ends. -/
theorem bandPoint_mem_interior {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    bandPoint P a p ∈ (𝓡∂ (2 + 1)).interior (BordismB.cylinder S.surface).carrier :=
  ((contMDiffAt_bandPoint P a hp).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv (bijective_mfderiv_bandPoint P a hp).2
      BoundarylessManifold.isInteriorPoint

/-- The vector across the circle between the ends. -/
theorem bandFrame_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    bandFrame P a t φ =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a) (t, φ, 0)
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  have h := HasMFDerivAt.comp (g := bandPoint P a) (0 : ℝ)
    (f := fun r : ℝ => (t, φ, r))
    ((contMDiffAt_bandPoint P a (p := (t, φ, 0)) ht).mdifferentiableAt (by simp)).hasMFDerivAt
    ((hasFDerivAt_const (𝕜 := ℝ) t (0 : ℝ)).prodMk ((hasFDerivAt_const (𝕜 := ℝ) φ (0 : ℝ)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)))).hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv (1 : ℝ)

/-- A point of a band determines the circle, the height, the point of the circle and the depth. -/
theorem bandPoint_inj {a a' : Fin P.count} {p p' : ℝ × ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (hp' : p'.1 ∈ Icc (0 : ℝ) 1) (h : bandPoint P a p = bandPoint P a' p') :
    a = a' ∧ p.1 = p'.1 ∧ Circle.exp p.2.1 = Circle.exp p'.2.1 ∧ p.2.2 = p'.2.2 := by
  obtain ⟨h1, h2⟩ := CGP.cylinderPoint_inj S.surface hp hp' h
  have h3 := P.injective (a₁ := (a, (Circle.exp p.2.1, p.2.2)))
    (a₂ := (a', (Circle.exp p'.2.1, p'.2.2))) h2
  simp only [Prod.mk.injEq] at h3
  exact ⟨h3.1, h1, h3.2⟩

/-! ### Curves at the depth `0` -/

variable {t w : ℝ → ℝ} {K : Set ℝ} (ht : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ t K)
  (htK : MapsTo t K (Icc 0 1)) (hw : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w)

include ht htK hw

/-- The height and the point of the circle of a curve in a band. -/
theorem contMDiffOn_bandPath : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞
    (fun s => (Set.projIcc (0 : ℝ) 1 zero_le_one (t s), Circle.exp (w s))) K :=
  ((contMDiffOn_projIcc (n := ∞)).comp ht htK).prodMk
    (contMDiff_circleExp.comp hw).contMDiffOn

/-- A curve in a band is smooth, also at the ends. -/
theorem contMDiffOn_bandCurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞
    (fun s => bandPoint P a (t s, w s, 0)) K :=
  (cylinderDiffeomorph S.surface).symm.contMDiff.comp_contMDiffOn
    (((contMDiffOn_projIcc (n := ∞)).comp ht htK).prodMk
      ((P.isLocalDiffeomorph a).contMDiff.comp_contMDiffOn
        ((contMDiff_circleExp.comp hw).contMDiffOn.prodMk contMDiffOn_const)))

/-- Its framing across the circle is smooth. -/
theorem contMDiffOn_bandFrame : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
    (fun s => (⟨bandPoint P a (t s, w s, 0), bandFrame P a (t s) (w s)⟩ :
      TangentBundle (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier)) K := by
  intro s hs
  have hc : ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞
      fun l : (Icc (0 : ℝ) 1 × Circle) × ℝ =>
        (cylinderDiffeomorph S.surface).symm (l.1.1, P.annulus a (l.1.2, l.2)) :=
    (cylinderDiffeomorph S.surface).symm.contMDiff.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((P.isLocalDiffeomorph a).contMDiff.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))
  exact contMDiffWithinAt_vector_collar hc (contMDiffOn_bandPath ht htK hw s hs) (0 : ℝ) (1 : ℝ)

omit ht htK hw

/-- The vector across the circle read at the height and on the surface. -/
theorem bandFrame_proj {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight S.surface) (bandPoint P a (t, φ, 0))
      (bandFrame P a t φ) = (0 : ℝ) ∧
    (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (cylinderProj S.surface) (bandPoint P a (t, φ, 0))
      (bandFrame P a t φ) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (P.annulus a) (Circle.exp φ, 0)
        ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) := by
  have hx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun r : ℝ => P.annulus a (Circle.exp φ, r) :=
    (P.isLocalDiffeomorph a).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => bandPoint P a (t, φ, r)) 0 :=
    ((cylinderDiffeomorph S.surface).symm.contMDiff.comp
      ((contMDiff_const (c := Set.projIcc (0 : ℝ) 1 zero_le_one t)).prodMk hx)).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine ⟨?_, ?_⟩
  · have h := mfderiv_comp_apply (0 : ℝ)
      ((contMDiff_cylinderHeight S.surface).mdifferentiableAt (by simp)) hc (1 : ℝ)
    have he : (cylinderHeight S.surface ∘ fun r => bandPoint P a (t, φ, r)) = fun _ => t :=
      funext fun r => CGP.cylinderHeight_cylinderPoint S.surface ht _
    rw [he, mfderiv_const] at h
    exact h.symm
  · have h := mfderiv_comp_apply (0 : ℝ)
      ((CGP.contMDiff_cylinderProj S.surface).mdifferentiableAt (by simp)) hc (1 : ℝ)
    have he : (cylinderProj S.surface ∘ fun r => bandPoint P a (t, φ, r)) =
        fun r => P.annulus a (Circle.exp φ, r) :=
      funext fun r => CGP.cylinderProj_cylinderPoint S.surface _ _
    rw [he] at h
    refine h.symm.trans ?_
    exact DFunLike.congr_fun (((P.isLocalDiffeomorph a).contMDiff.mdifferentiableAt
      (x := (Circle.exp φ, (0 : ℝ))) (by simp)).hasMFDerivAt.comp (0 : ℝ)
        ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (Circle.exp φ) (0 : ℝ)).prodMk
          (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)))).mfderiv (1 : ℝ)

/-- A curve in a band which moves in height or around the circle is independent of the vector
across the circle. -/
theorem linearIndependent_bandFrame {T W : ℝ → ℝ}
    (hT : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ T (Icc 0 1)) (hTK : MapsTo T (Icc 0 1) (Icc 0 1))
    (hW : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ W) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {T' W' : ℝ}
    (hT' : HasDerivAt T T' s) (hW' : HasDerivAt W W' s) (hne : T' ≠ 0 ∨ W' ≠ 0) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun u => bandPoint P a (T u, W u, 0)) (Icc 0 1) s (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))),
      bandFrame P a (T s) (W s)] := by
  set c := fun u => bandPoint P a (T u, W u, 0)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)
  have hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c (Icc 0 1) s :=
    (contMDiffOn_bandCurve P a hT hTK hW s hs).mdifferentiableWithinAt (by simp)
  let H : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight S.surface) (c s)
  let J : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (cylinderProj S.surface) (c s)
  let A : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (P.annulus a) (Circle.exp (W s), 0)
  set V : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c (Icc 0 1) s (1 : ℝ)
  let e : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (W s) (1 : ℝ)
  have hHV : H V = T' := by
    have h := DFunLike.congr_fun (mfderiv_comp_mfderivWithin s
      ((contMDiff_cylinderHeight S.surface).mdifferentiableAt (by simp)) hc hu) (1 : ℝ)
    refine h.symm.trans ?_
    refine (DFunLike.congr_fun (mfderivWithin_congr (f := T) (f₁ := cylinderHeight S.surface ∘ c)
      (fun u hu' => CGP.cylinderHeight_cylinderPoint S.surface (hTK hu') _)
      (CGP.cylinderHeight_cylinderPoint S.surface (hTK hs) _)) (1 : ℝ)).trans ?_
    rw [mfderivWithin_eq_fderivWithin]
    exact (fderivWithin_derivWithin (f := T)).trans
      (hT'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs))
  have hJV : J V = W' • A (e, 0) := by
    have h := DFunLike.congr_fun (mfderiv_comp_mfderivWithin s
      ((CGP.contMDiff_cylinderProj S.surface).mdifferentiableAt (by simp)) hc hu) (1 : ℝ)
    have he : cylinderProj S.surface ∘ c = fun u => P.annulus a (Circle.exp (W u), 0) :=
      funext fun u => CGP.cylinderProj_cylinderPoint S.surface _ _
    rw [he] at h
    refine h.symm.trans ?_
    have hd := ((P.isLocalDiffeomorph a).contMDiff.mdifferentiableAt
      (x := (Circle.exp (W s), (0 : ℝ))) (by simp)).hasMFDerivAt.comp s
        ((((contMDiff_circleExp (m := ∞)).mdifferentiableAt (x := W s)
          (by simp)).hasMFDerivAt.comp s hW'.hasFDerivAt.hasMFDerivAt).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) s))
    have hw := hd.hasMFDerivWithinAt.mfderivWithin hu (s := Icc (0 : ℝ) 1)
    refine (DFunLike.congr_fun hw (1 : ℝ)).trans ?_
    let E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (W s)
    show A (E ((1 : ℝ) * W'), 0) = W' • A (E 1, 0)
    rw [one_mul, ← map_smul]
    refine congrArg A (Prod.ext ?_ (by simp))
    show E W' = W' • E 1
    rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨hHF, hJF⟩ := bandFrame_proj P a (hTK hs) (W s)
  have hinj : Injective A :=
    ((P.isLocalDiffeomorph a _).mfderivToContinuousLinearEquiv (by simp)).injective
  have he0 : e ≠ 0 := fun h => by
    have := ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) (W s)).mfderivToContinuousLinearEquiv
      (by simp)).injective (a₁ := (1 : ℝ)) (a₂ := 0) (h.trans (map_zero _).symm)
    exact one_ne_zero (α := ℝ) this
  refine LinearIndependent.pair_iff.2 fun α β h => ?_
  set U := bandFrame P a (T s) (W s)
  have h1 : H (α • V + β • U) = H 0 := congrArg H h
  have h2 : J (α • V + β • U) = J 0 := congrArg J h
  rw [map_add, map_smul, map_smul, map_zero, hHV, show H U = 0 from hHF,
    smul_zero, add_zero, smul_eq_mul] at h1
  rw [map_add, map_smul, map_smul, map_zero, hJV, show J U = A (0, 1)
    from hJF, smul_smul, ← map_smul, ← map_smul, ← map_add] at h2
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hinj (h2.trans (map_zero _).symm))
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, mul_zero, zero_add,
    smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at h3 h4
  refine ⟨?_, h4⟩
  rcases hne with hne | hne
  · exact (mul_eq_zero.1 h1).resolve_right hne
  · exact (mul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right he0)).resolve_right hne

end FieldTheoryResults.RTDefect

end
