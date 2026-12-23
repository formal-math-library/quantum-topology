import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.Khovanov.Torsion.Mirror

/-!
# The bracket of a relabelled mirror image is the transposed complex

If a relabelling that keeps the order of the crossings carries the mirror image of a code `D` to a
code `D'`, the enhanced states of `D` and `D'` correspond, with heights and degrees subtracted
from the number of crossings, and a sign for each state turns the transposed matrix of the
differential of `D` into the matrix of the differential of `D'`.
-/

namespace Export

open Diagram KhovanovB

/-- A bijection of crossings that keeps their order has no inversions. -/
theorem reorderSign_of_strictMono {n m : ℕ} (π : Fin n ≃ Fin m) (hπ : StrictMono π)
    (s : Fin n → Bool) : CubeRelabel.reorderSign π s = 1 := by
  have h : CubeRelabel.inversions π s = 0 := by
    rw [CubeRelabel.inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨k, l⟩ - ⟨hkl, -, -, hlk⟩
    exact lt_asymm (hπ hkl) hlk
  rw [CubeRelabel.reorderSign, h, pow_zero]

section

variable {D D' : PD} {e : D.mirror.Crossing ≃ D'.Crossing} {r : D.mirror.Crossing → ZMod 4}

/-- The enhanced states of a code and of a relabelling of its mirror image, the smoothings and
the labels being opposite. -/
noncomputable def mirrorIsoStateEquiv (h : D.mirror.IsIsoVia D' e r) :
    EnhancedState D ≃ EnhancedState D' :=
  (mirrorStateEquiv D).trans (EnhancedState.isoEquiv h)

/-- Corresponding states have heights that add up to the number of crossings. -/
theorem height_mirrorIsoStateEquiv (h : D.mirror.IsIsoVia D' e r) (x : EnhancedState D) :
    (mirrorIsoStateEquiv h x).height = (D.numCrossings : ℤ) - x.height := by
  rw [← height_mirrorState x, height_eq_cube, height_eq_cube]
  have he : EnhancedState.equivSigma D' (mirrorIsoStateEquiv h x) =
      PlanarCube.isoEquiv h (EnhancedState.equivSigma D.mirror (mirrorState x)) :=
    (EnhancedState.equivSigma D').apply_symm_apply _
  rw [he, PlanarCube.height_isoEquiv]

/-- Corresponding states have degrees that add up to the number of crossings. -/
theorem qDegree_mirrorIsoStateEquiv (h : D.mirror.IsIsoVia D' e r) (x : EnhancedState D) :
    (mirrorIsoStateEquiv h x).qDegree = (D.numCrossings : ℤ) - x.qDegree := by
  rw [← qDegree_mirrorState x, qDegree_eq_cube, qDegree_eq_cube]
  have he : EnhancedState.equivSigma D' (mirrorIsoStateEquiv h x) =
      PlanarCube.isoEquiv h (EnhancedState.equivSigma D.mirror (mirrorState x)) :=
    (EnhancedState.equivSigma D').apply_symm_apply _
  rw [he, PlanarCube.qDegree_isoEquiv]

/-- The matrix of the differential of the relabelled mirror image is the transpose, up to the
signs of the states. -/
theorem incidence_mirrorIsoStateEquiv (h : D.mirror.IsIsoVia D' e r) (hmono : StrictMono e)
    (x y : EnhancedState D) :
    incidence D' (mirrorIsoStateEquiv h y) (mirrorIsoStateEquiv h x) =
      mirrorSign x.state * mirrorSign y.state * incidence D x y := by
  have he : ∀ z, EnhancedState.equivSigma D' (mirrorIsoStateEquiv h z) =
      PlanarCube.isoEquiv h (EnhancedState.equivSigma D.mirror (mirrorState z)) :=
    fun z => (EnhancedState.equivSigma D').apply_symm_apply _
  rw [incidence_eq_planarCube D'.isPlanar, he, he,
    PlanarCube.incidence_isoEquiv h D.mirror.isPlanar, reorderSign_of_strictMono e hmono,
    reorderSign_of_strictMono e hmono, one_mul, one_mul,
    ← incidence_eq_planarCube D.mirror.isPlanar,
    incidence_mirrorState (isMergeSplit_of_isPlanar D.isPlanar)]

/-- The signed bijection of chains between a code and a relabelling of its mirror image. -/
noncomputable def mirrorIsoChainEquiv (R : Type*) [CommRing R] (h : D.mirror.IsIsoVia D' e r) :
    (EnhancedState D → R) ≃ₗ[R] (EnhancedState D' → R) where
  toFun v y := (mirrorSign ((mirrorIsoStateEquiv h).symm y).state : R) *
    v ((mirrorIsoStateEquiv h).symm y)
  map_add' u v := funext fun _ => mul_add _ _ _
  map_smul' a v := funext fun _ => by simp [mul_left_comm]
  invFun v x := (mirrorSign x.state : R) * v (mirrorIsoStateEquiv h x)
  left_inv v := funext fun x => by
    simp [← mul_assoc, ← Int.cast_mul, mirrorSign_mul_self]
  right_inv v := funext fun y => by
    simp [← mul_assoc, ← Int.cast_mul, mirrorSign_mul_self]

/-- The value of the signed bijection of chains at a corresponding state. -/
theorem mirrorIsoChainEquiv_apply (R : Type*) [CommRing R] (h : D.mirror.IsIsoVia D' e r)
    (v : EnhancedState D → R) (x : EnhancedState D) :
    mirrorIsoChainEquiv R h v (mirrorIsoStateEquiv h x) = (mirrorSign x.state : R) * v x := by
  simp [mirrorIsoChainEquiv]

/-- The signed bijection carries the chains of one bidegree to those of the reversed bidegree. -/
theorem map_mirrorIsoChainEquiv_bracketPiece (R : Type*) [CommRing R]
    (h : D.mirror.IsIsoVia D' e r) (i j : ℤ) :
    (bracketPiece R D i j).map (mirrorIsoChainEquiv R h).toLinearMap =
      bracketPiece R D' ((D.numCrossings : ℤ) - i) ((D.numCrossings : ℤ) - j) := by
  refine le_antisymm ?_ fun w hw => ⟨(mirrorIsoChainEquiv R h).symm w, ?_,
    LinearEquiv.apply_symm_apply _ w⟩
  · rintro _ ⟨v, hv, rfl⟩ y hy
    obtain ⟨x, rfl⟩ := (mirrorIsoStateEquiv h).surjective y
    rw [LinearEquiv.coe_coe, mirrorIsoChainEquiv_apply] at hy
    obtain ⟨h1, h2⟩ := hv x (right_ne_zero_of_mul hy)
    rw [height_mirrorIsoStateEquiv, qDegree_mirrorIsoStateEquiv, h1, h2]
    exact ⟨rfl, rfl⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hw (mirrorIsoStateEquiv h x) (right_ne_zero_of_mul hx)
    rw [height_mirrorIsoStateEquiv] at h1
    rw [qDegree_mirrorIsoStateEquiv] at h2
    omega

/-- The signed bijection carries the transposed differential to the differential. -/
theorem mirrorIsoChainEquiv_transpose (R : Type*) [CommRing R] (h : D.mirror.IsIsoVia D' e r)
    (hmono : StrictMono e) (v : EnhancedState D → R) :
    mirrorIsoChainEquiv R h (fun x => ∑ y, (incidence D x y : R) * v y) =
      KhovanovB.differential R D' (mirrorIsoChainEquiv R h v) := by
  funext z
  obtain ⟨x, rfl⟩ := (mirrorIsoStateEquiv h).surjective z
  rw [mirrorIsoChainEquiv_apply, differential_apply, ← (mirrorIsoStateEquiv h).sum_comp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mirrorIsoChainEquiv_apply, incidence_mirrorIsoStateEquiv h hmono, Int.cast_mul,
    Int.cast_mul]
  have hy : (mirrorSign y.state : R) * (mirrorSign y.state : R) = 1 := by
    rw [← Int.cast_mul, mirrorSign_mul_self, Int.cast_one]
  linear_combination -((mirrorSign x.state : R) * (incidence D x y : R) * v y) * hy

/-- The entries of the matrix of the differential in the standard basis. -/
theorem toMatrix'_differential (R : Type*) [CommRing R] (D : PD) (x y : EnhancedState D) :
    LinearMap.toMatrix' (KhovanovB.differential R D) y x = (incidence D x y : R) := by
  rw [LinearMap.toMatrix'_apply, differential_apply, Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- The signed bijection intertwines the matrix transpose of the differential of a code with the
differential of a relabelling of its mirror image. -/
theorem mirrorIsoChainEquiv_toLin'_transpose (R : Type*) [CommRing R]
    (h : D.mirror.IsIsoVia D' e r) (hmono : StrictMono e) (v : EnhancedState D → R) :
    mirrorIsoChainEquiv R h
        (Matrix.toLin' (LinearMap.toMatrix' (KhovanovB.differential R D)).transpose v) =
      KhovanovB.differential R D' (mirrorIsoChainEquiv R h v) := by
  rw [← mirrorIsoChainEquiv_transpose R h hmono]
  congr 1
  funext x
  rw [Matrix.toLin'_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact congrArg (· * v y) (toMatrix'_differential R D x y)

end

end Export
