/-
Squeezing the slabs of the standard handlebodies towards their bottoms.
-/
import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.RelKauffman.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Squeezing the slabs of the standard handlebodies

The map `p ↦ p - c sin² (π p₂ / 2) e₂` of space fixes the planes at even heights and lowers those
at odd heights by `c`.  For `0 ≤ c ≤ 1/4` it is a diffeomorphism of space which carries every
standard handlebody into itself.

## Main results

* `Export.SlabSqueeze.squeeze_mem`: the standard handlebodies are carried into themselves.
* `Export.SlabSqueeze.squeeze_mem_slab`: in a slab the image stays below the lowered top.
* `Export.SlabSqueeze.preserves_squeeze`, `Export.SlabSqueeze.preserves_unsqueeze`: the map and
  its inverse preserve the orientation of space.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Export.SlabSqueeze

variable {genera : List ℕ}

/-- The amount by which odd heights are lowered at the time `u`. -/
def drop (u : ℝ) : ℝ := Real.sin (Real.pi * u / 2) ^ 2 / 4

/-- The height map at the time `u`. -/
def height (u z : ℝ) : ℝ := z - drop u * Real.sin (Real.pi * z / 2) ^ 2

theorem drop_nonneg (u : ℝ) : 0 ≤ drop u := by unfold drop; positivity

theorem drop_le (u : ℝ) : drop u ≤ 1 / 4 := by
  unfold drop
  linarith [Real.sin_sq_le_one (Real.pi * u / 2)]

theorem drop_zero : drop 0 = 0 := by simp [drop]

theorem drop_one : drop 1 = 1 / 4 := by simp [drop]

theorem height_two_mul (u : ℝ) (m : ℕ) : height u (2 * m) = 2 * m := by
  have : Real.pi * (2 * m) / 2 = (m : ℝ) * Real.pi := by ring
  simp [height, this, Real.sin_nat_mul_pi]

theorem height_two_mul_add_one (u : ℝ) (m : ℕ) :
    height u (2 * m + 1) = 2 * m + 1 - drop u := by
  have h : Real.pi * (2 * m + 1) / 2 = (m : ℝ) * Real.pi + Real.pi / 2 := by ring
  have h2 : Real.sin (Real.pi * (2 * m + 1) / 2) ^ 2 = 1 := by
    rw [h, Real.sin_add_pi_div_two, Real.cos_sq', Real.sin_nat_mul_pi]
    norm_num
  simp [height, h2]

theorem height_le (u z : ℝ) : height u z ≤ z :=
  sub_le_self _ (mul_nonneg (drop_nonneg u) (sq_nonneg _))

theorem sub_le_height (u z : ℝ) : z - 1 / 4 ≤ height u z := by
  have h := mul_le_mul (drop_le u) (Real.sin_sq_le_one (Real.pi * z / 2)) (sq_nonneg _)
    (by norm_num)
  unfold height
  linarith

theorem hasDerivAt_height (u z : ℝ) :
    HasDerivAt (height u) (1 - drop u *
      (2 * Real.sin (Real.pi * z / 2) * (Real.cos (Real.pi * z / 2) * (Real.pi / 2)))) z := by
  have h : HasDerivAt (fun y => Real.pi * y / 2) (Real.pi / 2) z := by
    simpa [mul_div_assoc] using ((hasDerivAt_id z).const_mul (Real.pi / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [id]; ring)
  have := (hasDerivAt_id z).sub ((h.sin.pow 2).const_mul (drop u))
  refine this.congr_deriv ?_
  simp

theorem height_deriv_pos (u z : ℝ) :
    0 < 1 - drop u *
      (2 * Real.sin (Real.pi * z / 2) * (Real.cos (Real.pi * z / 2) * (Real.pi / 2))) := by
  set s := Real.sin (Real.pi * z / 2)
  set c := Real.cos (Real.pi * z / 2)
  have h1 : 2 * s * c ≤ 1 := by
    nlinarith [sq_nonneg (s - c), Real.sin_sq_add_cos_sq (Real.pi * z / 2)]
  have h2 : 2 * s * (c * (Real.pi / 2)) ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  nlinarith [drop_nonneg u, drop_le u, Real.pi_le_four, Real.pi_pos]

theorem strictMono_height (u : ℝ) : StrictMono (height u) :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_height u z).deriv]
    exact height_deriv_pos u z

theorem contDiff_height : ContDiff ℝ ∞ fun p : ℝ × ℝ => height p.1 p.2 := by
  unfold height drop
  fun_prop

theorem continuous_height (u : ℝ) : Continuous (height u) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_height u z).continuousAt

theorem surjective_height (u : ℝ) : Function.Surjective (height u) := fun y => by
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show y - 1 ≤ y + 1 by linarith)
    (continuous_height u).continuousOn
    (show y ∈ Icc (height u (y - 1)) (height u (y + 1)) from
      ⟨by linarith [height_le u (y - 1)], by linarith [sub_le_height u (y + 1)]⟩)
  exact ⟨z, hz⟩

/-- The height map at one time as a homeomorphism of the line. -/
def heightHomeomorph (u : ℝ) : ℝ ≃ₜ ℝ :=
  ((strictMono_height u).orderIsoOfSurjective _ (surjective_height u)).toHomeomorph

theorem heightHomeomorph_apply (u z : ℝ) : heightHomeomorph u z = height u z := rfl

theorem contDiff_heightHomeomorph_symm (u : ℝ) : ContDiff ℝ ∞ (heightHomeomorph u).symm :=
  (heightHomeomorph u).contDiff_symm_deriv (fun z => (height_deriv_pos u z).ne')
    (fun z => hasDerivAt_height u z)
    (show ContDiff ℝ ∞ (height u) from contDiff_height.comp (contDiff_const.prodMk contDiff_id))

/-- The squeeze of space at the time `u`. -/
def squeeze (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + (height u (p 2) - p 2) • EuclideanSpace.single 2 1

/-- The inverse of the squeeze at the time `u`. -/
def unsqueeze (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + ((heightHomeomorph u).symm (p 2) - p 2) • EuclideanSpace.single 2 1

theorem squeeze_two (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    squeeze u p 2 = height u (p 2) := by
  simp [squeeze]

theorem unsqueeze_two (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    unsqueeze u p 2 = (heightHomeomorph u).symm (p 2) := by
  simp [unsqueeze]

theorem spacePlaneCoord_squeeze (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    spacePlaneCoord (squeeze u p) = spacePlaneCoord p := by
  apply Complex.ext <;> simp [spacePlaneCoord, squeeze]

theorem spacePlaneCoord_unsqueeze (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    spacePlaneCoord (unsqueeze u p) = spacePlaneCoord p := by
  apply Complex.ext <;> simp [spacePlaneCoord, unsqueeze]

theorem unsqueeze_squeeze (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    unsqueeze u (squeeze u p) = p := by
  have h : (heightHomeomorph u).symm (height u (p 2)) = p 2 :=
    (heightHomeomorph u).symm_apply_apply (p 2)
  rw [unsqueeze, squeeze_two, h, squeeze, add_assoc, ← add_smul]
  simp

theorem squeeze_unsqueeze (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    squeeze u (unsqueeze u p) = p := by
  have h : height u ((heightHomeomorph u).symm (p 2)) = p 2 :=
    (heightHomeomorph u).apply_symm_apply (p 2)
  rw [squeeze, unsqueeze_two, h, unsqueeze, add_assoc, ← add_smul]
  simp

theorem squeeze_zero (p : EuclideanSpace ℝ (Fin 3)) : squeeze 0 p = p := by
  simp [squeeze, height, drop_zero]

theorem contDiff_squeeze :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => squeeze q.1 q.2 := by
  have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  exact contDiff_snd.add
    (((contDiff_height.comp (contDiff_fst.prodMk h2)).sub h2).smul contDiff_const)

theorem contDiff_squeeze_apply (u : ℝ) : ContDiff ℝ ∞ (squeeze u) :=
  contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_unsqueeze (u : ℝ) : ContDiff ℝ ∞ (unsqueeze u) := by
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact contDiff_id.add
    ((((contDiff_heightHomeomorph_symm u).comp h2).sub h2).smul contDiff_const)

theorem injective_squeeze (u : ℝ) : Function.Injective (squeeze u) :=
  Function.LeftInverse.injective (unsqueeze_squeeze u)

theorem injective_unsqueeze (u : ℝ) : Function.Injective (unsqueeze u) :=
  Function.LeftInverse.injective (squeeze_unsqueeze u)

theorem preserves_squeeze (u : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (squeeze u) := by
  have h := Manifold.Orientation.euclidean_preserves_of_isotopy (n := 3)
    (F := fun v => squeeze (v * u)) (G := fun v => unsqueeze (v * u))
    (contDiff_squeeze.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
    (fun v => (contDiff_unsqueeze _).differentiable (by simp))
    (fun v p => unsqueeze_squeeze _ p) (fun p => by simp [squeeze_zero])
  rwa [one_mul] at h

theorem preserves_unsqueeze (u : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (unsqueeze u) :=
  Manifold.Orientation.Preserves.diffeomorph_symm (o := Manifold.Orientation.euclidean 3)
    (o' := Manifold.Orientation.euclidean 3)
    (f := { toFun := squeeze u
            invFun := unsqueeze u
            left_inv := unsqueeze_squeeze u
            right_inv := squeeze_unsqueeze u
            contMDiff_toFun := (contDiff_squeeze_apply u).contMDiff
            contMDiff_invFun := (contDiff_unsqueeze u).contMDiff })
    (preserves_squeeze u)

/-- In a slab the height map stays below the lowered top. -/
theorem height_mem_slab (u : ℝ) {m : ℕ} {z : ℝ} (hz : z ∈ Ioo (2 * m : ℝ) (2 * m + 1)) :
    height u z ∈ Ioo (2 * m : ℝ) (2 * m + 1 - drop u) :=
  ⟨height_two_mul u m ▸ strictMono_height u hz.1,
    height_two_mul_add_one u m ▸ strictMono_height u hz.2⟩

/-- The standard handlebodies are carried into themselves. -/
theorem squeeze_mem (u : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandlebodies genera) : squeeze u p ∈ standardHandlebodies genera := by
  obtain ⟨k, hk, h1, h2⟩ := hp
  refine ⟨k, ?_, by rwa [spacePlaneCoord_squeeze], fun i => by
    rw [spacePlaneCoord_squeeze]; exact h2 i⟩
  rw [squeeze_two]
  have := height_mem_slab u hk
  exact ⟨this.1, by linarith [this.2, drop_nonneg u]⟩

/-- A point of the handlebodies whose image is in a slab is in this slab, and its image is below
the lowered top of it. -/
theorem squeeze_mem_slab (u : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandlebodies genera) {m : ℕ}
    (hm : squeeze u p 2 ∈ Ioo (2 * m : ℝ) (2 * m + 1)) :
    p 2 ∈ Ioo (2 * m : ℝ) (2 * m + 1) ∧ squeeze u p 2 < 2 * m + 1 - drop u := by
  obtain ⟨k, hk, -, -⟩ := hp
  have h := height_mem_slab u hk
  rw [squeeze_two] at hm ⊢
  have h1 : ((k : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    push_cast; linarith [h.1, hm.2, drop_nonneg u]
  have h2 : (m : ℝ) < (((k : ℕ) + 1 : ℕ) : ℝ) := by
    push_cast; linarith [h.2, hm.1, drop_nonneg u]
  have hmk : m = (k : ℕ) := by
    have := Nat.cast_lt.1 h1; have := Nat.cast_lt.1 h2; omega
  subst hmk
  exact ⟨hk, h.2⟩

/-- The squeeze of the standard handlebodies at the time `u`. -/
def squeezeHandlebodies (u : ℝ) (x : standardHandlebodies genera) : standardHandlebodies genera :=
  ⟨squeeze u x, squeeze_mem u x.2⟩

theorem contMDiff_squeezeHandlebodies :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × standardHandlebodies genera => squeezeHandlebodies q.1 q.2 := by
  rw [Manifold.contMDiff_opens_iff]
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      fun q : ℝ × standardHandlebodies genera => (q.1, (q.2 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
  exact contDiff_squeeze.contMDiff.comp h

theorem contMDiff_squeezeHandlebodies_apply (u : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (squeezeHandlebodies (genera := genera) u) :=
  contMDiff_squeezeHandlebodies.comp (contMDiff_const.prodMk contMDiff_id)

theorem injective_squeezeHandlebodies (u : ℝ) :
    Function.Injective (squeezeHandlebodies (genera := genera) u) := fun _ _ h =>
  Subtype.ext (injective_squeeze u (congrArg Subtype.val h))

theorem preserves_squeezeHandlebodies (u : ℝ) :
    (standardHandlebodiesOrientation genera).Preserves (standardHandlebodiesOrientation genera)
      (squeezeHandlebodies u) :=
  Manifold.Orientation.preserves_restrictOpens_of_eq
    ((contDiff_squeeze_apply u).contMDiff.of_le (by simp)) (fun x => preserves_squeeze u x)
    fun _ => rfl

theorem squeezeHandlebodies_zero :
    squeezeHandlebodies (genera := genera) 0 = id := funext fun x => Subtype.ext (squeeze_zero x)

end Export.SlabSqueeze

end
