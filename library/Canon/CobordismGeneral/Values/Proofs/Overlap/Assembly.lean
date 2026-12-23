import Canon.CobordismGeneral.Slices.Proofs.Local
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Halves
import Canon.CobordismGeneral.Values.Proofs.Overlap.Band
import Canon.CobordismGeneral.Values.Proofs.Overlap.Excision
import Canon.CobordismGeneral.Values.Proofs.Overlap.Glue

/-!
# Theories on the overlap are those of the bordisms without critical points

When a target sees the tilted products with the interval as equivalences over the empty set and
over the open convex sets of last times on which one coordinate keeps a nonzero sign, it does so
over all nonzero last times, as theories glue over open sets of last times on both sides.  The
products are equivalences onto the bordisms without critical points, so the tilt of these into
the overlap is seen as an equivalence too.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_precomp_bandPart_ne_zero`: all nonzero last times.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_overlapTilt_of`: the tilt into the overlap.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord valueSub value)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

open CobordismGeneral.Slices (slicedType forgetLast)

variable {k : ℕ}

/-- A subdiagram, read in one direction more. -/
def readSub {F : Local.Diagram k} (s : Local.Sub F) : Local.Sub (forgetLast k ⋙ F) where
  set d := s.set ((forgetLast k).obj d)
  map_mem a _ z hz := s.map_mem ((forgetLast k).map a) z hz

/-- The last times without the height. -/
def equatorTimes (k : ℕ) : C((slicedType (k + 1)).Value, Fin (k + 1) → ℝ) :=
  ⟨fun x a ↦ x.2.1 a.castSucc, continuous_pi fun a ↦
    (continuous_apply a.castSucc).comp (continuous_subtype_val.comp continuous_snd)⟩

/-- The last times. -/
def lastTimes (k : ℕ) : C((slicedType k).Value, Fin (k + 1) → ℝ) :=
  ⟨fun x ↦ x.2.1, continuous_subtype_val.comp continuous_snd⟩

variable {ε : ℝ} (h : ε ≠ 0) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)}

/-- The tilted products send the bordisms over a set into those over its band. -/
theorem mapsInto_bandMap (U : Set (Fin (k + 1) → ℝ)) :
    Local.Sub.MapsInto (bandMap k ε h) (readSub (timesOver k U))
      (timesOver (k + 1) (bandSet U)) :=
  fun {d L} z hz ↦ (((bandPart ε h U).app d).app L ⟨z, hz⟩).2

/-- **From convex sets to all nonzero last times.** -/
theorem isWeakEquivalence_precomp_bandPart_ne_zero (hC : IsSymmetricMonoidalComplete C)
    (hempty : Canon.IsWeakEquivalence (mapSpace.precomp (bandPart ε h ∅) (Local.model C)))
    (hconvex : ∀ U, IsOpen U → Convex ℝ U → U.Nonempty →
      (∃ i, (∀ b ∈ U, 0 < b i) ∨ ∀ b ∈ U, b i < 0) →
      Canon.IsWeakEquivalence (mapSpace.precomp (bandPart ε h U) (Local.model C))) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (bandPart ε h {b | b ≠ 0}) (Local.model C)) := by
  refine isWeakEquivalence_precomp_restrictMap_ne_zero
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
    (bandMap k ε h) (fun U ↦ readSub (timesOver k U)) (fun U ↦ timesOver (k + 1) (bandSet U))
    (fun U V hUV _ _ z hz ↦ valueSub_colour_mono (lastTimes k) hUV z hz)
    (fun U V hUV ↦ valueSub_colour_mono (equatorTimes k) hUV)
    (fun U V ↦ congrArg readSub (valueSub_colour_inter (lastTimes k) U V))
    (valueSub_colour_inter (equatorTimes k)) (mapsInto_bandMap h) (fun U V hU hV ↦ ?_)
    (fun U V hU hV ↦ isWeakEquivalence_precomp_colour_union_le (c := equatorTimes k)
      (fun _ _ ↦ rfl) hU hV hC) hempty hconvex
  exact isWeakEquivalence_precomp_forgetLast_colour_union_le (c := lastTimes k)
    (fun _ _ ↦ rfl) hU hV hC

/-- **The tilt into the overlap**: targets for which the tilted products are equivalences over
the empty set and over the convex sets see the tilt of the bordisms without critical points into
the overlap as an equivalence. -/
theorem isWeakEquivalence_precomp_overlapTilt_of (hC : IsSymmetricMonoidalComplete C)
    (hempty : Canon.IsWeakEquivalence (mapSpace.precomp (bandPart ε h ∅) (Local.model C)))
    (hconvex : ∀ U, IsOpen U → Convex ℝ U → U.Nonempty →
      (∃ i, (∀ b ∈ U, 0 < b i) ∨ ∀ b ∈ U, b i < 0) →
      Canon.IsWeakEquivalence (mapSpace.precomp (bandPart ε h U) (Local.model C))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (overlapTilt (n := k) h) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let src : forgetLast k ⋙ fieldBord (slicedType k) ⟶
      forgetLast k ⋙ (timesOver k {b | b ≠ 0}).toDiagram :=
    Local.Sub.lift (𝟙 _) (readSub (timesOver k {b | b ≠ 0})) fun {d L} σ p ↦ (value
      (σ : StructuredFamily (fieldStructure (slicedType k)) _ _ _) p).2.2
  have hsrc : IsIso src :=
    ⟨Functor.whiskerLeft (forgetLast k) (timesOver k {b | b ≠ 0}).ι,
      Local.Sub.lift_ι (𝟙 _) (readSub (timesOver k {b | b ≠ 0})) _,
      (cancel_mono (readSub (timesOver k {b | b ≠ 0})).ι).1 rfl⟩
  let toFrames : (CobordismLow.Slices.regularSub (framingStructure (k + 1))).toDiagram ⟶
      (regularFrames k).toDiagram :=
    Local.Sub.lift ((CobordismLow.Slices.regularSub (framingStructure (k + 1))).ι ≫
      (Assembly.framesIso (k + 1)).hom) (regularFrames k) fun z ↦ z.2
  have hfrom : ∀ {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
      (z : ((regularFrames k).toDiagram.obj d).obj L),
      (CobordismLow.Slices.regularSub (framingStructure (k + 1))).Mem
        ((((regularFrames k).ι ≫ (Assembly.framesIso (k + 1)).inv).app d).app L z) := fun {d L} z ↦
    (congrArg CobordismLow.Slices.IsRegular (congrArg
      (fun t : fieldBord (frameType (k + 1) (k + 1)) ⟶ fieldBord (frameType (k + 1) (k + 1)) ↦
        ((t.app d).app L z.1).1) (Assembly.framesIso (k + 1)).inv_hom_id)).mpr z.2
  have hframes : IsIso toFrames :=
    ⟨Local.Sub.lift ((regularFrames k).ι ≫ (Assembly.framesIso (k + 1)).inv) _ hfrom,
      (cancel_mono (CobordismLow.Slices.regularSub (framingStructure (k + 1))).ι).1
        ((congrArg ((CobordismLow.Slices.regularSub (framingStructure (k + 1))).ι ≫ ·)
          (Assembly.framesIso (k + 1)).hom_inv_id).trans (Category.comp_id _)),
      (cancel_mono (regularFrames k).ι).1
        ((congrArg ((regularFrames k).ι ≫ ·)
          (Assembly.framesIso (k + 1)).inv_hom_id).trans (Category.comp_id _))⟩
  have he : timesOver (k + 1) (bandSet (k := k) {b | b ≠ 0}) = overlapSub k :=
    Local.Sub.ext fun _ ↦ ⟨fun hz p ↦ Function.ne_iff.1 (hz p), fun hz p ↦ Function.ne_iff.2 (hz p)⟩
  have hsq : src ≫ bandPart ε h {b | b ≠ 0} ≫ Local.Sub.homOfLE he.le =
      CobordismGeneral.Slices.toRegular ≫ toFrames ≫ overlapTilt h :=
    (cancel_mono (overlapSub k).ι).1 rfl
  have : IsIso (Local.Sub.homOfLE he.le) :=
    ⟨Local.Sub.homOfLE he.ge, (Local.Sub.homOfLE_comp _ _).trans rfl,
      (Local.Sub.homOfLE_comp _ _).trans rfl⟩
  have h₁ : Canon.IsWeakEquivalence (mapSpace.precomp
      (src ≫ bandPart ε h {b | b ≠ 0} ≫ Local.Sub.homOfLE he.le)
      (Local.model C)) := by
    rw [Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
    exact (((Local.isLocal_of_isIso _).isWeakEquivalence hT).comp
      (isWeakEquivalence_precomp_bandPart_ne_zero h hC hempty hconvex)).comp
        ((Local.isLocal_of_isIso src).isWeakEquivalence hT)
  rw [hsq, ← Category.assoc, Canon.mapSpace.precomp_comp] at h₁
  exact (Canon.IsWeakEquivalence.comp_iff_left
    (((CobordismGeneral.Slices.isLocal_toRegular k).comp
      (Local.isLocal_of_isIso toFrames)).isWeakEquivalence hT)).1 h₁

end CobordismGeneral.Values
