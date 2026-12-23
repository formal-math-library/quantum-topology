/-
The signed area of two vectors of the plane.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand

/-!
# The signed area of two vectors

The signed area is antisymmetric and homogeneous in each vector, and it is the imaginary part of
the Hermitian product.
-/

namespace FloerAnalysis.BP

theorem signedArea_swap (u v : ℂ) : signedArea u v = -signedArea v u := by
  simp [signedArea]; ring

theorem signedArea_smul_left (u v : ℂ) (r : ℝ) :
    signedArea (r • u) v = r * signedArea u v := by
  simp [signedArea]; ring

theorem signedArea_smul_snd (u v : ℂ) (r : ℝ) :
    signedArea u (r • v) = r * signedArea u v := by
  simp [signedArea]; ring

/-- The signed area as an imaginary part. -/
theorem signedArea_eq_im (u v : ℂ) : signedArea u v = (starRingEnd ℂ u * v).im := by
  simp [signedArea]; ring

end FloerAnalysis.BP
