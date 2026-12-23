/-
Slabs over quadrilaterals of different shapes are not close.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Shape
import Canon.Lemmas.ComplementaryLemmas.Pinching.SpaceOrbits

/-!
# The shape of a slab

The distance of two points of hyperbolic space is at least that of the points of the plane under
them. Therefore the arcs between opposite sides tell the structures over different quadrilaterals on
the slab apart.

## Main results

* `Pinching.dist_shadow_le`
* `Pinching.DisjointMirrors.IsIdealPolygon.le_iInf_hyperbolicDist`
* `Pinching.Slab.isotopy_apply_eq_sign`
-/

open Set UpperHalfPlane Matrix Hyperboloid
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- **The shadow does not increase distances.** -/
theorem dist_shadow_le {v u : Fin (3 + 1) → ℝ} (hv : v ∈ upperSheet 3) (hu : u ∈ upperSheet 3) :
    dist (shadow ⟨v, upperSheet_subset_tube hv⟩) (shadow ⟨u, upperSheet_subset_tube hu⟩) ≤
      hyperbolicDist v u := by
  have h1 := scale_smul_spaceVec ⟨v, upperSheet_subset_tube hv⟩
  have h2 := scale_smul_spaceVec ⟨u, upperSheet_subset_tube hu⟩
  generalize shadow ⟨v, upperSheet_subset_tube hv⟩ = z at *
  generalize shadow ⟨u, upperSheet_subset_tube hu⟩ = w at *
  dsimp only at h1 h2
  generalize scale v = c at *
  generalize scale u = d at *
  generalize level v = t at *
  generalize level u = s at *
  subst h1 h2
  obtain ⟨h3, hc⟩ := smul_spaceVec_mem_upperSheet_iff.1 hv
  obtain ⟨h4, hd⟩ := smul_spaceVec_mem_upperSheet_iff.1 hu
  have h5 : -minkowskiForm (c • spaceVec z t) (d • spaceVec w s) =
      c * d * Real.cosh (dist z w) - c * t * (d * s) := by
    have h6 := minkowskiForm_spaceVec z w t s
    rw [minkowskiForm_eq] at h6 ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -(c * d) * h6
  have h6 : 1 + |c * t * (d * s)| ≤ c * d := by
    refine le_of_sq_le_sq ?_ (mul_pos hc hd).le
    have h7 : (c * d) ^ 2 = (1 + |c * t| ^ 2) * (1 + |d * s| ^ 2) := by
      rw [sq_abs, sq_abs]
      linear_combination -(1 + d ^ 2 * s ^ 2) * h3 - c ^ 2 * h4
    rw [h7, abs_mul]
    nlinarith [sq_nonneg (|c * t| - |d * s|)]
  have h7 := Real.one_le_cosh (dist z w)
  have h8 := le_abs_self (c * t * (d * s))
  have h9 := abs_nonneg (c * t * (d * s))
  have h10 := mul_le_mul_of_nonneg_right h6 (zero_le_one.trans h7)
  have h11 := mul_le_mul_of_nonneg_left h7 h9
  refine (Real.arcosh_cosh dist_nonneg).ge.trans ?_
  rw [hyperbolicDist, h5, Real.arcosh_le_arcosh] <;> linarith

namespace DisjointMirrors

variable {ι : Type*} {D : DisjointMirrors PGL(2, ℝ) ℍ ι} {w : ι → Geodesic}

/-- **A bound for the distance of two orbits in space** by distances in the polygon. -/
theorem IsIdealPolygon.le_iInf_hyperbolicDist {κ : Type} [Finite ι] [Nonempty ι]
    (hD : D.IsIdealPolygon w) {N : Set Square} (e : (Σ _ : κ, D.chamber) ≃ₜ (Nᶜ : Set Square))
    {r : ℝ} {P Q : Set Square} (h : ∀ i (p q : D.chamber), (e ⟨i, p⟩).1 ∈ P → (e ⟨i, q⟩).1 ∈ Q →
      r ≤ dist (p : ℍ) q) {b b' : Σ _ : κ, D.SpaceOrbits} (hb : (hD.spaceHomeo e b).1.1 ∈ P)
    (hb' : (hD.spaceHomeo e b').1.1 ∈ Q) :
    ENNReal.ofReal r ≤ ⨅ (j : κ) (v : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)))
      (u : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)))
      (_ : v.1 ∈ upperSheet 3 ∧ u.1 ∈ upperSheet 3 ∧
        (⟨j, Quot.mk _ v⟩ : Σ _ : κ, D.SpaceOrbits) = b ∧
        (⟨j, Quot.mk _ u⟩ : Σ _ : κ, D.SpaceOrbits) = b'),
      ENNReal.ofReal (hyperbolicDist v.1 u.1) := by
  refine le_iInf fun j => le_iInf fun v => le_iInf fun u => le_iInf fun ⟨hv, hu, h1, h2⟩ => ?_
  subst h1 h2
  exact ENNReal.ofReal_le_ofReal ((h j _ _ hb hb').trans ((D.dist_fold_le _ _).trans
    (dist_shadow_le hv hu)))

end DisjointMirrors

/-- **An isotopy keeps the sides of the slab.** -/
theorem Slab.isotopy_apply_eq_sign {F : C(unitInterval × Slab, Slab)} (h0 : ∀ x, F (0, x) = x)
    (hF : ∀ t x, Nonempty (orbifold.isotropyGroup (F (t, x)) ≃* orbifold.isotropyGroup x))
    {i : Fin 2} {s : Bool} {x : Slab} (hx : x.1.1 i = Square.sign s) (t : unitInterval) :
    (F (t, x)).1.1 i = Square.sign s := by
  classical
  refine Square.eq_sign_of_path (γ := fun t => (F (t, x)).1) (by fun_prop) (fun t h => ?_)
    (by rwa [h0]) t
  have h1 := Nat.card_congr (hF t x).some.toEquiv
  rw [card_isotropyGroup, card_isotropyGroup, if_pos h, if_neg (Square.notMem_openSquare hx)] at h1
  omega

end ComplementaryLemmas.Pinching
