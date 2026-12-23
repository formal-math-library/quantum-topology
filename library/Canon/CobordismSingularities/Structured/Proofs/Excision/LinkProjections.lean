import Canon.CobordismSingularities.Structured.Proofs.Excision.Config
import Canon.Other.Proofs.HigherCategory.Bordism.SmoothFamily

/-!
# Local projections onto the links

The strata of the links over nearby frames are covered by finitely many open sets of coordinates,
each with projections of it onto the stratum, smooth along it and continuous in the frame, which
on the stratum forget some radial coordinates that are small there.  As the walls move with these
coordinates, a wall is known from its values on the images of the projections.

## Main definitions

* `CobordismSingularities.Structured.Excision.linkVectorsAt`: points of links with vectors along
  them.
* `CobordismSingularities.Structured.Excision.clearRadial`, `shiftRadial`: radial coordinates
  forgotten and moved.
* `CobordismSingularities.Structured.Excision.HasLinkProjections X`: local projections exist.

## Main results

* `CobordismSingularities.Structured.Excision.walls_of_clearRadial`: walls from cleared points.
-/

open Set Canon.Bordism
open HigherBord (extendZero)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} {X : ConfigShape n k}

/-- The points of the stratum `j` of the link over a frame with the vectors along it. -/
def linkVectorsAt (X : ConfigShape n k) (i : Fin k) (f : X.Frame i.succ) (j : Fin ((i : ℕ) + 1)) :
    Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {z | ∃ r, (z.1, r) ∈ X.link i f j ∧ ((z.2, 0) : Ambient n) ∈ Submodule.span ℝ (range r.vec)}

/-- The radial coordinates in `I` of a point of a link of codimension `i + 1` set to zero. -/
def clearRadial {i : ℕ} (I : Finset (Fin i)) (e : ℕ → ℝ) : ℕ → ℝ :=
  fun q ↦ if ∃ i' ∈ I, q = radialCoord i i' then 0 else e q

/-- The radial coordinates in `I` of a point of a link of codimension `i + 1`, put at those of the
same codimensions in length `k`. -/
def shiftRadial (k : ℕ) {i : ℕ} (I : Finset (Fin i)) : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
  ∑ i' ∈ I, (LinearMap.single ℝ (fun _ : ℕ ↦ ℝ) (radialCoord k i')).comp
    (LinearMap.proj (radialCoord i i'))

/-- The moved radial coordinates as a sum of points of one coordinate. -/
theorem shiftRadial_apply (k : ℕ) {i : ℕ} (I : Finset (Fin i)) (e : ℕ → ℝ) :
    shiftRadial k I e = ∑ i' ∈ I, Pi.single (radialCoord k i') (e (radialCoord i i')) := by
  simp [shiftRadial]

/-- The radial coordinates of different codimensions of a link differ. -/
theorem radialCoord_injective {i : ℕ} :
    Function.Injective fun i' : Fin i ↦ radialCoord i i' := fun a b h ↦ by
  simp only [radialCoord] at h
  have := a.isLt
  have := b.isLt
  exact Fin.ext (by omega)

/-- **Walls from cleared points.**  When the walls move with the radial coordinates in `I` below
`c`, the offset of a point and a vector is that of the cleared ones moved by those coordinates. -/
theorem walls_of_clearRadial {i : Fin k} {β : StratumRep X i.succ} {c : ℝ} {j : ℕ}
    {I : Finset (Fin i)} (hI : ∀ i' ∈ I, j ≤ (i' : ℕ))
    (htr : ∀ i' ∈ I, IsTranslated i i' c β) {e u pt V : ℕ → ℝ}
    (hpos : ∀ i' ∈ I, 0 ≤ e (radialCoord i i') ∧ e (radialCoord i i') < c)
    (h : ((clearRadial I e, (clearRadial I u, 0)), (pt, V)) ∈ β.walls j) :
    ((e, (u, 0)), (pt + shiftRadial k I e, V + shiftRadial k I u)) ∈ β.walls j := by
  induction I using Finset.induction_on generalizing e u with
  | empty =>
    simp only [shiftRadial, Finset.sum_empty, LinearMap.zero_apply, add_zero]
    have h0 : ∀ x, clearRadial (∅ : Finset (Fin i)) x = x := fun x ↦ funext fun q ↦ by
      simp [clearRadial]
    rwa [h0, h0] at h
  | insert a s ha ih =>
    have hclear : ∀ e' : ℕ → ℝ, clearRadial s (Function.update e' (radialCoord i a) 0) =
        clearRadial (insert a s) e' := fun e' ↦ funext fun q ↦ by
      simp only [clearRadial, Finset.mem_insert, exists_eq_or_imp, Function.update_apply]
      by_cases hs : ∃ i' ∈ s, q = radialCoord i i' <;> by_cases hq : q = radialCoord i a <;>
        simp [hs, hq]
    have hne : ∀ i' ∈ s, radialCoord (i : ℕ) i' ≠ radialCoord i a := fun i' hi' he ↦
      ha (radialCoord_injective he ▸ hi')
    have hshift : ∀ e' : ℕ → ℝ, shiftRadial k (insert a s) e' =
        Pi.single (radialCoord k a) (e' (radialCoord i a)) +
          shiftRadial k s (Function.update e' (radialCoord i a) 0) := fun e' ↦ by
      simp only [shiftRadial_apply, Finset.sum_insert ha]
      exact congrArg _ (Finset.sum_congr rfl fun i' hi' ↦ by
        rw [Function.update_of_ne (hne i' hi')])
    have hsingle : ∀ e' : ℕ → ℝ, Pi.single (radialCoord (i : ℕ) a) (e' (radialCoord i a)) +
        Function.update e' (radialCoord i a) 0 = e' := fun e' ↦ funext fun q ↦ by
      by_cases hq : q = radialCoord i a
      · subst hq
        simp
      · simp [Function.update_of_ne hq, Pi.single_eq_of_ne hq]
    rw [← hclear, ← hclear] at h
    have ih' := ih (fun i' hi' ↦ hI i' (Finset.mem_insert_of_mem hi'))
      (fun i' hi' ↦ htr i' (Finset.mem_insert_of_mem hi'))
      (e := Function.update e (radialCoord i a) 0) (u := Function.update u (radialCoord i a) 0)
      (fun i' hi' ↦ by
        rw [Function.update_of_ne (hne i' hi')]
        exact hpos i' (Finset.mem_insert_of_mem hi')) h
    have ha' := htr a (Finset.mem_insert_self _ _) j (hI a (Finset.mem_insert_self _ _)) _ _ _ _
      ih' (Function.update_self _ _ _) (e (radialCoord i a)) (u (radialCoord i a))
      (hpos a (Finset.mem_insert_self _ _)).1 (hpos a (Finset.mem_insert_self _ _)).2
    rw [hsingle, Prod.mk_add_mk, hsingle, add_zero] at ha'
    rw [hshift, hshift, add_left_comm pt, add_left_comm V]
    exact ha'

/-- The links have local projections: near each frame, for every width `c`, finitely many open
sets of coordinates with cut-off functions in them which sum to one near the points of the
stratum and, on each, a family of maps into the stratum which on it is the forgetting of radial
coordinates that are less than `c` there; rotations of the frame change nothing. -/
def HasLinkProjections (X : ConfigShape n k) : Prop :=
  ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (f₀ : X.Frame i.succ) (c : ℝ), 0 < c →
    ∃ (U : Set (X.Frame i.succ)) (R : ℕ) (T : Type) (_ : Fintype T) (W : T → Set (Fin R → ℝ))
      (θ : T → (Fin R → ℝ) → ℝ) (I : T → Finset (Fin i))
      (p : T → X.Frame i.succ → (Fin R → ℝ) → (Fin R → ℝ)),
      IsOpen U ∧ f₀ ∈ U ∧
      (∀ g : Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ, ∀ f ∈ U,
        g • f ∈ U ∧ ∀ t, p t (g • f) = p t f) ∧
      (∀ t, IsOpen (W t) ∧ ContDiff ℝ ∞ (θ t) ∧ tsupport (θ t) ⊆ W t ∧
        IsSmoothAlongFibres (fun q : (Fin R → ℝ) × X.Frame i.succ ↦ p t q.2 q.1) (W t ×ˢ U) ∧
        ∀ i' ∈ I t, (j : ℕ) ≤ (i' : ℕ)) ∧
      ∀ f ∈ U, (∀ t, ∀ y ∈ W t, (extendZero R (p t f y), 0) ∈ linkVectorsAt X i f j) ∧
        ∀ z ∈ linkVectorsAt X i f j, ∃ y v, z = (extendZero R y, extendZero R v) ∧
          (∀ᶠ y' in 𝓝 y, ∑ t, θ t y' = 1) ∧
          ∀ t, y ∈ W t →
            (∀ i' ∈ I t, 0 ≤ z.1 (radialCoord i i') ∧ z.1 (radialCoord i i') < c) ∧
            (extendZero R (p t f y), extendZero R (fderiv ℝ (p t f) y v)) =
              (clearRadial (I t) z.1, clearRadial (I t) z.2) ∧
            (clearRadial (I t) z.1, clearRadial (I t) z.2) ∈ linkVectorsAt X i f j

end CobordismSingularities.Structured.Excision
