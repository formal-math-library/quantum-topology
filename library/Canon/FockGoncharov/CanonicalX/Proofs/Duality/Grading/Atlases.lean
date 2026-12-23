import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice
import Canon.FockGoncharov.ExtendedAtlas
import Canon.FockGoncharov.PositiveSpace
import Canon.Lemmas.FockGoncharov.HoleRescaling
import Canon.Lemmas.FockGoncharov.PositiveAtlas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The three atlases of the duality are positive

A flip of either space is undone by the flip at the same edge, so the variables are positive
rational functions of the coordinates of every chart; the images of the charts under the
involutions of the holes inherit this. Good functions are therefore read chart by chart.

## Main statements

* `ConjectureProofs.FGDuality.isPositiveAtlas_xAtlas`, `isPositiveAtlas_aAtlas`,
  `isPositiveAtlas_extendedAAtlas`.
* `mem_goodLaurent_xAtlas` and its companions: membership chart by chart.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section Flip

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E) (k : E)

/-- A second flip at the same edge gives the first `A`-coordinates back. -/
theorem aFlip_flip_cancel (a : E → K) (hk : a k ≠ 0) (hk' : aFlip Γ k a k ≠ 0) :
    aFlip (Γ.flip k) k (aFlip Γ k a) = a := by
  by_cases h : Γ.IsLoop k
  · simp [flip_of_isLoop Γ k h, aFlip, h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, -, r4, r5, -⟩ := flip_rot Γ k h
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  simp only [aFlip, if_neg h, Function.update_self] at hk'
  funext e
  by_cases he : e = k
  · subst he
    simp only [aFlip, if_neg h', if_neg h, Function.update_self, r1, r2, r4, r5,
      Function.update_of_ne hp, Function.update_of_ne hq, Function.update_of_ne hr,
      Function.update_of_ne hs]
    rw [div_eq_iff hk', mul_div_cancel₀ _ hk]
    ring
  · simp [aFlip, h, h', he]

/-- The `A`-chart after one more flip. -/
theorem aChart_concat (a : E → K) (w : List E) :
    aChart Γ a (w ++ [k]) = aFlip (flips Γ w) k (aChart Γ a w) := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons j w ih => exact ih (Γ.flip j) (aFlip Γ j a)

/-- The `X`-chart after one more flip. -/
theorem xChart_concat (x : E → K) (w : List E) :
    xChart Γ x (w ++ [k]) = xFlip (flips Γ w) k (xChart Γ x w) := by
  induction w generalizing Γ x with
  | nil => rfl
  | cons j w ih => exact ih (Γ.flip j) (xFlip Γ j x)

end Flip

section Atlases

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The `A`-coordinates of every chart of a ribbon graph are positive in the variables. -/
theorem isPositiveIn_aAtlas (w : List E) (e : E) : IsPositiveIn coord (aAtlas Γ w e) :=
  isPositiveIn_aChart Γ (fun e => .coord e) w e

/-- The `X`-coordinates of every chart of a ribbon graph are positive in the variables. -/
theorem isPositiveIn_xAtlas (w : List E) (e : E) : IsPositiveIn coord (xAtlas Γ w e) :=
  isPositiveIn_xChart Γ (fun e => .coord e) w e

/-- No `A`-coordinate of a chart vanishes. -/
theorem aAtlas_ne_zero (w : List E) (e : E) : aAtlas Γ w e ≠ 0 :=
  (isPositiveIn_aAtlas Γ w e).ne_zero_of_coord

/-- No `X`-coordinate of a chart vanishes. -/
theorem xAtlas_ne_zero (w : List E) (e : E) : xAtlas Γ w e ≠ 0 :=
  (isPositiveIn_xAtlas Γ w e).ne_zero_of_coord

/-- The variables are positive in the coordinates of every `X`-chart. -/
theorem isPositiveIn_coord_xAtlas (w : List E) (e : E) :
    IsPositiveIn (xAtlas Γ w) (coord e) := by
  induction w using List.reverseRecOn generalizing e with
  | nil => exact .coord e
  | append_singleton w k ih =>
    refine (ih e).trans fun e' => ?_
    have h := xFlip_xFlip (flips Γ w) k (xAtlas Γ w)
      (IsPositiveIn.one.add (isPositiveIn_xAtlas Γ w k)).ne_zero_of_coord
    rw [← congrFun h e', show xAtlas Γ (w ++ [k]) = _ from xChart_concat Γ k coord w]
    exact isPositiveIn_xFlip _ k (fun e => .coord e) e'

/-- The variables are positive in the coordinates of every `A`-chart. -/
theorem isPositiveIn_coord_aAtlas (w : List E) (e : E) :
    IsPositiveIn (aAtlas Γ w) (coord e) := by
  induction w using List.reverseRecOn generalizing e with
  | nil => exact .coord e
  | append_singleton w k ih =>
    refine (ih e).trans fun e' => ?_
    have h := aFlip_flip_cancel (flips Γ w) k (aAtlas Γ w) (aAtlas_ne_zero Γ w k)
      (isPositiveIn_aFlip _ k (isPositiveIn_aAtlas Γ w) k).ne_zero_of_coord
    rw [← congrFun h e', show aAtlas Γ (w ++ [k]) = _ from aChart_concat Γ k coord w]
    exact isPositiveIn_aFlip _ k (fun e => .coord e) e'

variable [Fintype E]

/-- The charts of the `X`-space form a positive atlas. -/
theorem isPositiveAtlas_xAtlas : IsPositiveAtlas (xAtlas Γ) :=
  isPositiveAtlas_of_coord (isPositiveIn_xAtlas Γ) (isPositiveIn_coord_xAtlas Γ)

/-- The charts of the ribbon graphs on the `A`-space form a positive atlas. -/
theorem isPositiveAtlas_aAtlas : IsPositiveAtlas (aAtlas Γ) :=
  isPositiveAtlas_of_coord (isPositiveIn_aAtlas Γ) (isPositiveIn_coord_aAtlas Γ)

omit [DecidableEq E] [Fintype E] in
/-- A ring homomorphism keeps positive rational functions positive. -/
theorem isPositiveIn_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {x : E → K} {g : K}
    (h : IsPositiveIn x g) : IsPositiveIn (fun e => f (x e)) (f g) :=
  h.induction_on (P := fun g => IsPositiveIn (fun e => f (x e)) (f g)) (fun e => .coord e)
    (by rw [map_one]; exact .one) (fun h h' => by rw [map_add]; exact h.add h')
    (fun h h' => by rw [map_mul]; exact h.mul h') fun h => by rw [map_inv₀]; exact h.inv

/-- The involution of a set of holes sends a variable to the rescaled variable. -/
theorem decorationInvolution_apply_coord (σ : Finset Γ.Hole) (e : E) :
    decorationInvolution Γ σ (coord e) = twist Γ σ coord e :=
  rescaleSubst_coord Γ σ e

/-- The involution of a set of holes is its own inverse. -/
theorem decorationInvolution_invol (σ : Finset Γ.Hole) (f : FractionRing (MvPolynomial E ℤ)) :
    decorationInvolution Γ σ (decorationInvolution Γ σ f) = f :=
  RingHom.congr_fun (rescaleSubst_comp_self Γ σ) f

/-- The charts of the ribbon graphs and their images under the involutions form a positive
atlas. -/
theorem isPositiveAtlas_extendedAAtlas : IsPositiveAtlas (extendedAAtlas Γ) := by
  have hσ : ∀ σ e, IsPositiveIn coord (decorationInvolution Γ σ (coord e)) := fun σ e => by
    rw [decorationInvolution_apply_coord]
    exact isPositiveIn_twist Γ (fun e => .coord e) σ e
  refine isPositiveAtlas_of_coord (fun c e => ?_) fun c e => ?_
  · exact (isPositiveIn_map (decorationInvolution Γ c.1).toRingHom
      (isPositiveIn_aAtlas Γ c.2 e)).trans (hσ c.1)
  · have h : IsPositiveIn (aAtlas Γ c.2) (decorationInvolution Γ c.1 (coord e)) :=
      (hσ c.1 e).trans (isPositiveIn_coord_aAtlas Γ c.2)
    have h' := isPositiveIn_map (decorationInvolution Γ c.1).toRingHom h
    rw [show (decorationInvolution Γ c.1).toRingHom (decorationInvolution Γ c.1 (coord e)) = _
      from decorationInvolution_invol Γ c.1 (coord e)] at h'
    exact h'

/-- Good Laurent polynomials of the `X`-space, chart by chart. -/
theorem mem_goodLaurent_xAtlas {f : FractionRing (MvPolynomial E ℤ)} :
    f ∈ goodLaurent (xAtlas Γ) ↔ ∀ w, f ∈ Subring.closure
      (Set.range (xAtlas Γ w) ∪ Set.range fun e => (xAtlas Γ w e)⁻¹) := by
  rw [goodLaurent_eq (isPositiveAtlas_xAtlas Γ), Subring.mem_iInf]

/-- Good positive Laurent polynomials of the `X`-space, chart by chart. -/
theorem mem_goodPositive_xAtlas {f : FractionRing (MvPolynomial E ℤ)} :
    f ∈ goodPositive (xAtlas Γ) ↔ ∀ w, f ∈ Subsemiring.closure
      (Set.range (xAtlas Γ w) ∪ Set.range fun e => (xAtlas Γ w e)⁻¹) := by
  rw [goodPositive_eq (isPositiveAtlas_xAtlas Γ), Subsemiring.mem_iInf]

/-- Good Laurent polynomials of the charts of the ribbon graphs, chart by chart. -/
theorem mem_goodLaurent_aAtlas {f : FractionRing (MvPolynomial E ℤ)} :
    f ∈ goodLaurent (aAtlas Γ) ↔ ∀ w, f ∈ Subring.closure
      (Set.range (aAtlas Γ w) ∪ Set.range fun e => (aAtlas Γ w e)⁻¹) := by
  rw [goodLaurent_eq (isPositiveAtlas_aAtlas Γ), Subring.mem_iInf]

/-- Good positive Laurent polynomials of the charts of the ribbon graphs, chart by chart. -/
theorem mem_goodPositive_aAtlas {f : FractionRing (MvPolynomial E ℤ)} :
    f ∈ goodPositive (aAtlas Γ) ↔ ∀ w, f ∈ Subsemiring.closure
      (Set.range (aAtlas Γ w) ∪ Set.range fun e => (aAtlas Γ w e)⁻¹) := by
  rw [goodPositive_eq (isPositiveAtlas_aAtlas Γ), Subsemiring.mem_iInf]

/-- A chart moved by an involution sees a function as the chart itself sees its image. -/
theorem mem_closure_extendedAAtlas (σ : Finset Γ.Hole) (w : List E)
    (f : FractionRing (MvPolynomial E ℤ)) :
    (f ∈ Subring.closure (Set.range (extendedAAtlas Γ (σ, w)) ∪
        Set.range fun e => (extendedAAtlas Γ (σ, w) e)⁻¹) ↔
      decorationInvolution Γ σ f ∈ Subring.closure
        (Set.range (aAtlas Γ w) ∪ Set.range fun e => (aAtlas Γ w e)⁻¹)) ∧
    (f ∈ Subsemiring.closure (Set.range (extendedAAtlas Γ (σ, w)) ∪
        Set.range fun e => (extendedAAtlas Γ (σ, w) e)⁻¹) ↔
      decorationInvolution Γ σ f ∈ Subsemiring.closure
        (Set.range (aAtlas Γ w) ∪ Set.range fun e => (aAtlas Γ w e)⁻¹)) := by
  set s := (decorationInvolution Γ σ).toRingHom
  have hgen : s '' (Set.range (aAtlas Γ w) ∪ Set.range fun e => (aAtlas Γ w e)⁻¹) =
      Set.range (extendedAAtlas Γ (σ, w)) ∪ Set.range fun e => (extendedAAtlas Γ (σ, w) e)⁻¹ := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    refine congr_arg₂ (· ∪ ·) rfl (congrArg Set.range (funext fun e => ?_))
    exact map_inv₀ _ _
  have hs : ∀ g, s (s g) = g := decorationInvolution_invol Γ σ
  constructor
  · rw [← hgen, ← RingHom.map_closure]
    exact ⟨fun ⟨g, hg, hgf⟩ => by rw [← hgf]; exact (hs g).symm ▸ hg, fun h => ⟨_, h, hs f⟩⟩
  · rw [← hgen, ← RingHom.map_closureS]
    exact ⟨fun ⟨g, hg, hgf⟩ => by rw [← hgf]; exact (hs g).symm ▸ hg, fun h => ⟨_, h, hs f⟩⟩

/-- A function is good for the extended atlas exactly when its images under all the involutions
are good for the charts of the ribbon graphs. -/
theorem mem_goodLaurent_extendedAAtlas {f : FractionRing (MvPolynomial E ℤ)} :
    f ∈ goodLaurent (extendedAAtlas Γ) ↔
      ∀ σ, decorationInvolution Γ σ f ∈ goodLaurent (aAtlas Γ) := by
  rw [goodLaurent_eq (isPositiveAtlas_extendedAAtlas Γ), Subring.mem_iInf]
  simp only [mem_goodLaurent_aAtlas, Prod.forall, (mem_closure_extendedAAtlas Γ _ _ f).1]

/-- A function is good positive for the extended atlas exactly when its images under all the
involutions are good positive for the charts of the ribbon graphs. -/
theorem mem_goodPositive_extendedAAtlas {f : FractionRing (MvPolynomial E ℤ)} :
    f ∈ goodPositive (extendedAAtlas Γ) ↔
      ∀ σ, decorationInvolution Γ σ f ∈ goodPositive (aAtlas Γ) := by
  rw [goodPositive_eq (isPositiveAtlas_extendedAAtlas Γ), Subsemiring.mem_iInf]
  simp only [mem_goodPositive_aAtlas, Prod.forall, (mem_closure_extendedAAtlas Γ _ _ f).2]

end Atlases

end ConjectureProofs.FGDuality
