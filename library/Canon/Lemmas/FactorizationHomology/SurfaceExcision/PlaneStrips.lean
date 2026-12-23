/-
Open subsets of a surface that are images of the plane, and the strips of the plane.
-/
import Canon.Lemmas.FactorizationHomology.PlaneJacobian
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PlaneIsotopy

/-!
# Inclusions between images of the plane

An inclusion between two open subsets of a surface that are both images of embeddings of the
plane has an inverse up to isotopy.  The horizontal strips of the plane are such subsets.

* `FactorizationHomology.Surface.isIsotopyEquivalence_homOfLE_of_range_eq`
* `FactorizationHomology.Surface.exists_hom_plane_range_eq_strip`
-/

universe u

open CategoryTheory Set
open scoped Topology

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- An open subset that is the image of an embedding of the plane receives an embedding of the
plane onto it. -/
theorem exists_surjective_hom_restrict {M : Surface.{u} s} {U : TopologicalSpace.Opens M}
    (f : Surface.plane.{u} s ⟶ M) (hf : range (Hom.toContinuousMap f) = U) :
    ∃ φ : Surface.plane.{u} s ⟶ M.restrict U,
      Function.Surjective (Hom.toContinuousMap φ) := by
  obtain ⟨φ, rfl⟩ := exists_comp_eq_of_range_subset (M.ofRestrict U) f (by
    rintro x hx
    exact ⟨⟨x, hf.le hx⟩, M.toContinuousMap_ofRestrict U _⟩)
  refine ⟨φ, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hf.ge y.2
  rw [Hom.toContinuousMap_comp] at hx
  exact ⟨x, Subtype.ext ((M.toContinuousMap_ofRestrict U _).symm.trans hx)⟩

/-- The inclusion of one image of the plane in another has an inverse up to isotopy. -/
theorem isIsotopyEquivalence_homOfLE_of_range_eq {M : Surface.{u} s}
    {U V : TopologicalSpace.Opens M} (h : U ≤ V) (f g : Surface.plane.{u} s ⟶ M)
    (hf : range (Hom.toContinuousMap f) = U) (hg : range (Hom.toContinuousMap g) = V) :
    IsIsotopyEquivalence (M.homOfLE h) := by
  obtain ⟨φ, hφ⟩ := exists_surjective_hom_restrict f hf
  obtain ⟨ψ, hψ⟩ := exists_surjective_hom_restrict g hg
  obtain ⟨l₀, h₁, h₂⟩ := isIsotopyEquivalence_of_surjective ψ hψ (φ ≫ M.homOfLE h)
  obtain ⟨lφ, -, hφ₂⟩ := isIsotopyEquivalence_of_surjective φ hφ φ
  refine ⟨l₀ ≫ φ, ?_, by simpa [Category.assoc] using h₂⟩
  have a := joined_comp_right (M.homOfLE h ≫ l₀ ≫ φ) hφ₂.symm
  have b := joined_comp lφ φ h₁
  simp only [Category.assoc, Category.id_comp] at a b
  exact a.trans (b.trans hφ₂)

/-- A horizontal strip of the plane is the image of an embedding of the plane: rescale the
second coordinate by `arctan`. -/
theorem exists_hom_plane_range_eq_strip (s : Bool) {a b : ℝ} (hab : a < b) :
    ∃ f : Surface.plane.{u} s ⟶ Surface.plane.{u} s,
      range (Hom.toContinuousMap f) = {x | (planeHomeo s x).2 ∈ Ioo a b} := by
  have hr : 0 < (b - a) / Real.pi := by
    have := Real.pi_pos
    exact div_pos (by linarith) this
  let β := IncreasingMap.arctanBox ((a + b) / 2) hr
  have hβ : ∀ t, β t = (a + b) / 2 + (b - a) / Real.pi * Real.arctan t := fun t => rfl
  have hπ : (b - a) / Real.pi * (Real.pi / 2) = (b - a) / 2 := by
    field_simp [Real.pi_ne_zero]
  refine ⟨planeProdHom s IncreasingMap.id β, Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [mem_ofPred_eq, planeHomeo_apply, toContinuousMap_planeProdHom]
    change β (ModelDisk.toPlane y 1) ∈ Ioo a b
    have h1 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (ModelDisk.toPlane y 1)) hr
    have h2 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan (ModelDisk.toPlane y 1)) hr
    rw [mul_neg] at h2
    rw [hβ, mem_Ioo]
    constructor <;> linarith
  · rw [mem_ofPred_eq, planeHomeo_apply] at hx
    let θ := (ModelDisk.toPlane x 1 - (a + b) / 2) / ((b - a) / Real.pi)
    have hθ₁ : -(Real.pi / 2) < θ := by
      rw [lt_div_iff₀ hr]; linarith [hx.1, hx.2]
    have hθ₂ : θ < Real.pi / 2 := by
      rw [div_lt_iff₀ hr]; linarith [hx.1, hx.2]
    refine ⟨ModelDisk.ofPlane (WithLp.toLp 2 ![ModelDisk.toPlane x 0, Real.tan θ]), ?_⟩
    refine (toContinuousMap_planeProdHom s _ _ _).trans ?_
    refine (congrArg ModelDisk.ofPlane ?_).trans (ModelDisk.ofPlane_toPlane x)
    ext i
    fin_cases i
    · simp [PlaneMap.prod]
    · simp [PlaneMap.prod]
      rw [hβ, Real.arctan_tan hθ₁ hθ₂]
      simp only [θ]
      rw [mul_div_cancel₀ _ hr.ne']
      ring

end Surface

end FactorizationHomology
