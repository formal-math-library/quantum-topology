/-
The matrix of an S-move of the one-holed torus and the modular relations on classes.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.QuarterTurn
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop

/-!
# Quarter turns and the modular relations

With `s = t_c t_b t_c` for left-handed twists about the curve and the closed seam, a homeomorphism
carrying the standard marking where `s⁻¹` carries it acts on classes as `(a, b) ↦ (b, -a)`.  Such
a quarter turn `S` squares to `-1`, and with `T` a left-handed twist about the curve it satisfies
`(ST)³ = S²` on classes.

## Main results

* `BordismPresentation.OneHoledTorus.image_longitude`: the closed seam of every standard chart.
* `BordismPresentation.OneHoledTorus.torusClass_image_triple_symm`: the classes after `s⁻¹`.
* `BordismPresentation.OneHoledTorus.torusClass_quarterTurn_twist_cube`: `(ST)³ = S²`.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

variable {M : Marking eSurface} {g k t : homeoGroup eSurface.orientation (∅ : Set Body)}

/-- The closed seam of every standard chart is the circle `w = i`. -/
theorem image_longitude {φ : ℂ → Body} (hφ : marking.IsStandardChart φ)
    (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = curve) : φ '' longitude = seam := by
  have hc : curve ∈ marking.curves := rfl
  have hq : chart outerPoint ∉ φ '' longitude := fun h => by
    rcases Markings.image_longitude_subset hφ.1 hh (Markings.subsingleton_points_inter hc) h with
      h | h
    · obtain ⟨x, -, hU⟩ := hφ.1.2.2.1
      exact connectedComponentIn_subset _ _ (hU.subset h) (Or.inl outer_mem_boundary)
    · exact disjoint_left.1 disjoint_curve h outer_mem_boundary
  have h : φ '' longitude ∈ marking.seams :=
    (hφ.2.symm.subset (mem_image_of_mem _ (mem_insert (segment ℝ leftPoint rightPoint) _))).1
  rw [seams_marking] at h
  rcases h with h | h | h
  exacts [h, absurd (h ▸ mem_arc_outer 0) hq, absurd (h ▸ mem_arc_outer 1) hq]

/-- A homeomorphism carrying the standard marking to the marking which `t_c t_b t_c` carries to it
turns `(a, b)` to `(b, -a)`. -/
theorem torusClass_image_triple_symm {tc tb : homeoGroup eSurface.orientation (∅ : Set Body)}
    (hc : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk tc))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk tb))
    (he : HomeoMod.mk k = HomeoMod.mk (tc * tb * tc))
    (hk : Marking.IsImage (X := eSurface) (k : Body ≃ₜ Body) M marking)
    (hg : Marking.IsImage (X := eSurface) (g : Body ≃ₜ Body) marking M) (γ : C(Circle, Body)) :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 1, -torusClass γ 0] := by
  have hk' : Marking.IsImage (X := eSurface)
      ((k⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) marking M := by
    simpa using hk.symm
  set δ := (((k⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
    C(Body, Body)).comp γ
  have e : ((k : Body ≃ₜ Body) : C(Body, Body)).comp δ = γ :=
    ContinuousMap.ext fun z => (k : Body ≃ₜ Body).apply_symm_apply (γ z)
  have h := (torusClass_eq_of_mk_eq he δ).trans (torusClass_twist_triple hc hb δ)
  rw [e] at h
  refine (torusClass_eq_of_isImage hg hk' γ).trans ?_
  show torusClass δ = _
  rw [h]
  ext i
  fin_cases i <;> simp

/-- A quarter turn `S` and a left-handed twist `T` about the curve satisfy `(ST)³ = S²` on
classes. -/
theorem torusClass_quarterTurn_twist_cube
    (hS : ∀ δ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp δ) =
      ![torusClass δ 1, -torusClass δ 0])
    (ht : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass (((((g * t) ^ 3 : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
        C(Body, Body)).comp γ) =
      torusClass ((((g * g : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
        C(Body, Body)).comp γ) := by
  have e : ∀ δ : C(Circle, Body),
      torusClass ((((g * t : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
        C(Body, Body)).comp δ) = ![torusClass δ 0 + torusClass δ 1, -torusClass δ 0] := fun δ => by
    show torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp
      (((t : Body ≃ₜ Body) : C(Body, Body)).comp δ)) = _
    rw [hS, torusClass_twist_curve ht]
    ext i
    fin_cases i <;> simp
  rw [pow_three]
  show torusClass (((((g * t : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body)) :
    C(Body, Body)).comp
      (((((g * t : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body)) :
    C(Body, Body)).comp
      (((((g * t : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body)) :
    C(Body, Body)).comp γ))) = torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp
      (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ))
  rw [e, e, e, hS, hS]
  ext i
  fin_cases i <;> simp

end BordismPresentation.OneHoledTorus
