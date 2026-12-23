/-
String links in a thickened surface in the two parts of the library.
-/
import Canon.Bridge.Proofs.Clasper.ProperLink
import Canon.Clasper.StringLink
import Canon.Lemmas.Clasper.SweptLink
import Canon.Lemmas.Clasper.VerticalLink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Joining
import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyExtension

/-!
# String links in a thickened surface in the two parts of the library

Over a surface modelled on the plane, links of arcs of `Clasper.Link` in the thickened surface
with the pattern of string links and string links of `Canon.SurfaceStringLink` are the same
objects.  Isotopic string links that are straight near their ends are equivalent by an ambient
isotopy.

## Main definitions and results

* `Clasper.CylinderLink I x`: the links of `Clasper.Link` in the cylinder over a surface with the
  pattern of string links over the points `x`.
* `Clasper.CylinderLink.toSurface`, `Clasper.CylinderLink.ofSurface`: the two conversions.
* `Clasper.CylinderLink.equivalent_of_straightJoined`: isotopy extension for string links.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

/-- The boundary of the cylinder over a surface is that of the product of the surface with the
interval. -/
theorem boundary_surfaceCylinderModel :
    (Canon.surfaceCylinderModel I).boundary (S × unitInterval) =
      (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := by
  ext q
  show (Canon.surfaceCylinderModel I).IsBoundaryPoint q ↔ (I.prod (𝓡∂ 1)).IsBoundaryPoint q
  simp only [ModelWithCorners.IsBoundaryPoint, Canon.surfaceCylinderModel,
    ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv,
    ModelWithCorners.transContinuousLinearEquiv_range, Function.comp_apply]
  erw [← Canon.planeLineEquiv.toHomeomorph.image_frontier]
  exact Canon.planeLineEquiv.injective.mem_set_image

/-- The links of `Clasper.Link` in the cylinder over a surface with the pattern of string links
over the points `x`. -/
abbrev CylinderLink (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H) (x : Fin n → S) :
    Type _ :=
  Link (Canon.surfaceCylinderModel I) (S × unitInterval)
    (fun e : Fin n × Bool => (x e.1, if e.2 then 1 else 0)) 0

variable [IsManifold I ∞ S] [T2Space S]

namespace CylinderLink

/-- A link of arcs as a string link of `Canon.SurfaceStringLink`. -/
def toSurface (γ : CylinderLink I x) : Canon.SurfaceStringLink I x where
  toProperLink := γ.toProperLink
  arc_zero i := by
    rw [Link.toProperLink_arc, projIcc_left]
    exact γ.arc_zero i
  arc_one i := by
    rw [Link.toProperLink_arc, projIcc_right]
    exact γ.arc_one i

/-- The arcs of the converted link. -/
@[simp] theorem toSurface_arc (γ : CylinderLink I x) (i : Fin n) (t : ℝ) :
    γ.toSurface.toProperLink.arc i t = γ.arc i (projIcc 0 1 zero_le_one t) := rfl

/-- An arc of the converted link covers the points of the arc. -/
theorem image_toSurface_arc (γ : CylinderLink I x) (i : Fin n) :
    γ.toSurface.toProperLink.arc i '' Icc 0 1 = range (γ.arc i) :=
  γ.image_toProperLink_arc i

/-- Equivalent links give isotopic string links. -/
theorem isIsotopic_toSurface {γ γ' : CylinderLink I x} (h : γ.Equivalent γ') :
    γ.toSurface.IsIsotopic γ'.toSurface :=
  h.isIsotopic_toProperLink

variable (hx : ∀ i, I.IsInteriorPoint (x i))

/-- A string link of `Canon.SurfaceStringLink` as a link of arcs. -/
def ofSurface (L : Canon.SurfaceStringLink I x) : CylinderLink I x where
  toLink := Link.noCircles
  arc i t := L.toProperLink.arc i t
  arc_zero' i := L.arc_zero i
  arc_one' i := L.arc_one i
  arc_contMDiff' i :=
    (L.toProperLink.isProperLinkFamily.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc
      fun t => t.2
  arc_mfderiv_ne_zero' i t h0 := by
    refine L.toProperLink.isProperLinkFamily.arc_velocity i t t.2 ?_
    have h := mfderivWithin_comp_projIcc_one (I := Canon.surfaceCylinderModel I)
      (f := fun s : Icc (0 : ℝ) 1 => L.toProperLink.arc i s) (w := t)
    rw [mfderivWithin_congr (f := L.toProperLink.arc i) (fun s hs => by simp [projIcc_of_mem _ hs])
      (by simp)] at h
    refine h.trans ?_
    rw [h0]
    rfl
  arc_injective' i i' t t' h := by
    obtain ⟨hi, ht⟩ := L.toProperLink.isProperLinkFamily.arc_injective i i' t t.2 t' t'.2 h
    exact ⟨hi, Subtype.ext ht⟩
  arc_ne_circle' _ _ j := j.elim0
  arc_mem_boundary_iff' i t := L.toProperLink.isProperLinkFamily.arc_boundary i t t.2
  arc_transverse' i t ht := by
    obtain ⟨ρ, hρ, hρ0, hne, -⟩ := exists_boundary_function_of_mem_interior (I := I) (hx i)
    refine ⟨edgeFunction ρ, ?_, fun q hq => edgeFunction_eq_zero_of_mem_boundary hρ0
      (boundary_surfaceCylinderModel.subset hq), fun h0 => ?_⟩
    · exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left _).2
        (contMDiff_edgeFunction hρ)
    have P := Canon.SurfaceStringLink.isProfile_of_isProperLinkFamily hx
      L.toProperLink.isProperLinkFamily L.arc_zero L.arc_one
    set p := fun r => (L.toProperLink.arc i r).1
    set h := fun r => ((L.toProperLink.arc i r).2 : ℝ)
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) (t : ℝ) t.2
    have hd : HasDerivWithinAt h (derivWithin h (Icc 0 1) t) (Icc 0 1) t :=
      ((P.height_smooth i).differentiableOn (by simp) _ t.2).hasDerivWithinAt
    have hq : HasDerivWithinAt (fun r => ρ (p r)) (derivWithin (fun r => ρ (p r)) (Icc 0 1) t)
        (Icc 0 1) t :=
      (((hρ.comp_contMDiffOn (P.shadow_smooth i)).contDiffOn.differentiableOn (by simp))
        _ t.2).hasDerivWithinAt
    have hG : HasDerivWithinAt (fun r => ρ (p r) * (h r * (1 - h r))) _ (Icc 0 1) t :=
      hq.mul (hd.mul (hd.const_sub 1))
    have hz := mfderivWithin_comp_projIcc_one (I := 𝓘(ℝ, ℝ))
      (f := fun s : Icc (0 : ℝ) 1 => edgeFunction ρ (L.toProperLink.arc i s)) (w := t)
    rw [mfderivWithin_congr (f := fun r => ρ (p r) * (h r * (1 - h r)))
      (fun r hr => by simp [projIcc_of_mem _ hr, edgeFunction, Clasper.height, p, h]) (by
        simp [edgeFunction, Clasper.height, p, h]), mfderivWithin_eq_fderivWithin] at hz
    have hz' : derivWithin (fun r => ρ (p r) * (h r * (1 - h r))) (Icc 0 1) t = 0 := by
      rw [derivWithin]
      refine hz.trans ?_
      rw [h0]
      rfl
    rw [hG.derivWithin hu] at hz'
    rcases ht with ht | ht <;>
      simp only [h, p, ht, L.arc_zero, L.arc_one, Set.Icc.coe_zero, Set.Icc.coe_one] at hz'
    · exact P.height_deriv_zero i (by simpa [hne] using hz')
    · exact P.height_deriv_one i (by simpa [hne] using hz')
  circle_mem_interior' j := j.elim0

/-- The arcs of the converted string link. -/
@[simp] theorem ofSurface_arc (L : Canon.SurfaceStringLink I x) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    (ofSurface hx L).arc i t = L.toProperLink.arc i t := rfl

/-- An arc of the converted string link covers the points of the arc. -/
theorem range_ofSurface_arc (L : Canon.SurfaceStringLink I x) (i : Fin n) :
    range ((ofSurface hx L).arc i) = L.toProperLink.arc i '' Icc 0 1 := by
  rw [image_eq_range]
  rfl

/-- Converting a string link there and back gives an isotopic one. -/
theorem isIsotopic_toSurface_ofSurface (L : Canon.SurfaceStringLink I x) :
    (ofSurface hx L).toSurface.IsIsotopic L := by
  refine Canon.ProperLink.isIsotopic_of_range_eq (fun j => j.elim0) fun i => ⟨?_, ?_, ?_⟩
  · exact ((ofSurface hx L).image_toSurface_arc i).trans (range_ofSurface_arc hx L i)
  · exact ((ofSurface hx L).toSurface.arc_zero i).trans (L.arc_zero i).symm
  · exact ((ofSurface hx L).toSurface.arc_one i).trans (L.arc_one i).symm

/-- Links of arcs that cover the same points are equivalent. -/
theorem equivalent_of_range_eq {γ γ' : CylinderLink I x}
    (h : ∀ i, range (γ.arc i) = range (γ'.arc i)) : γ.Equivalent γ' :=
  Link.Equivalent.of_range_eq (fun _ => Diffeomorph.refl _ _ _) contMDiff_snd rfl
    (fun _ _ => rfl) fun i => by simp [h i]

/-- A link converted there and back is equivalent to itself. -/
theorem equivalent_ofSurface_toSurface (γ : CylinderLink I x) :
    γ.Equivalent (ofSurface hx γ.toSurface) :=
  equivalent_of_range_eq fun i =>
    ((range_ofSurface_arc hx _ i).trans (γ.image_toSurface_arc i)).symm

include hx in
/-- Links of arcs whose string links are joined through links straight near their ends are
equivalent: such a family is the effect of an ambient isotopy. -/
theorem equivalent_of_straightJoined {γ γ' : CylinderLink I x}
    (h : Canon.SurfaceStringLink.StraightJoined I x γ.toSurface.arcs γ'.toSurface.arcs) :
    γ.Equivalent γ' := by
  obtain ⟨Ψ, η, hΨ, hη, hη2, hs, he⟩ := h
  obtain ⟨T, -, hT⟩ := Canon.ProperLink.exists_motion_of_family
    (Φ := fun (j : Fin 0) (_ : ℝ × ℝ) => j.elim0) (Ψ := Ψ) (fun j => j.elim0) hΨ.smooth
    (fun u => by convert hΨ.link u using 2) hη
    (fun i u v t ht hn => by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hn
      rcases hn with hn | hn
      · exact ((hs u).1 i t ⟨ht.1, hn⟩).trans ((hs v).1 i t ⟨ht.1, hn⟩).symm
      · exact ((hs u).2 i t ⟨hn, ht.2⟩).trans ((hs v).2 i t ⟨hn, ht.2⟩).symm) 0 1
  have hb : ∀ e : Fin n × Bool, (Canon.surfaceCylinderModel I).IsBoundaryPoint
      (x e.1, (if e.2 then 1 else 0 : unitInterval)) := fun e =>
    (Canon.SurfaceStringLink.isBoundaryPoint_iff
      (q := (x e.1, (if e.2 then 1 else 0 : unitInterval))) (hx e.1)).2 (by cases e.2 <;> simp)
  have himg : ∀ i, T.toFun 1 '' range (γ.arc i) = range (γ'.arc i) := fun i => by
    rw [← γ.image_toSurface_arc i, ← γ'.image_toSurface_arc i, image_image]
    refine image_congr fun t ht => ?_
    calc T.toFun 1 (γ.toSurface.arcs i t) = T.toFun 1 (Ψ i (0, t)) := by rw [(he i t ht).1]
      _ = Ψ i (1, t) := hT i t ht
      _ = γ'.toSurface.arcs i t := (he i t ht).2
  exact Link.Equivalent.of_linkMotion (J := Canon.surfaceCylinderModel I) T hb himg

end CylinderLink

end Clasper
