import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.PushedTree
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.StarSurgery
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TreeExists

/-!
# Surgery on two stars

Two stars of circles, framed `-1`, `-2`, `-3` each, hang on one more circle.  The surgery on the
six circles of the stars is the 3-sphere, and the circle left out goes to a knot in it.  Framed
`-12`, it goes to that knot with its Seifert framing.

## Main results

* `Disproofs.GukovManolescu.exists_isSurgeryMap_twoStars`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Plumbing Manifold3

noncomputable section

namespace Disproofs.GukovManolescu

/-- The circle on which each of the circles after the first hangs. -/
def twinParent (i : ℕ) : ℕ := if i = 2 ∨ i = 3 then 1 else if i = 5 ∨ i = 6 then 4 else 0

/-- The weights of the seven circles. -/
def twinWeight : Fin 7 → ℤ := ![-12, -1, -2, -3, -1, -2, -3]

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 7} {T : Tube L}

/-- The circles of the first star and one more circle. -/
def starAnd (b : Fin 7) (hb : 4 ≤ b) : Fin 4 ↪ Fin 7 :=
  ⟨![1, 2, 3, b], fun i j h => by revert b; revert i j; decide⟩

/-- The first star. -/
def firstStar : Fin 3 ↪ Fin 7 := ⟨![1, 2, 3], by decide⟩

/-- The second star. -/
def secondStar : Fin 3 ↪ Fin 7 := ⟨![4, 5, 6], by decide⟩

/-- The linking number of two circles of a tree of meridians. -/
theorem sphereLinkingNumber_of_ne {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {par : ℕ → ℕ}
    (h : IsMeridianTree L par) {a b : Fin n} (hab : a ≠ b) :
    L.sphereLinkingNumber a b =
      if (a < b ∧ par b = a.val) ∨ (b < a ∧ par a = b.val) then 1 else 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [h.sphereLinkingNumber_eq hlt]
    simp [hlt, hlt.not_gt]
  · rw [Link.sphereLinkingNumber_symm, h.sphereLinkingNumber_eq hlt]
    simp [hlt, hlt.not_gt]

/-- The linking numbers of the circles of the first star and one more circle. -/
theorem adj_starAnd : ∀ b i j, 4 ≤ b → i ≠ j →
    (if ((![1, 2, 3, b] : Fin 4 → Fin 7) i < ![1, 2, 3, b] j ∧
        twinParent (![1, 2, 3, b] j) = (![1, 2, 3, b] i : Fin 7).val) ∨
      ((![1, 2, 3, b] : Fin 4 → Fin 7) j < ![1, 2, 3, b] i ∧
        twinParent (![1, 2, 3, b] i) = (![1, 2, 3, b] j : Fin 7).val) then (1 : ℤ) else 0) =
      (![![-1, 1, 1, 0], ![1, -2, 0, 0], ![1, 0, -3, 0], ![0, 0, 0, twinWeight b]] :
        Fin 4 → Fin 4 → ℤ) i j := by
  decide

/-- The surgery on the first star does not change the framings of the circles of the second. -/
theorem framing_pushed_secondStar (h : IsMeridianTree L twinParent)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hw : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = twinWeight i)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink firstStar) 0 1
      (Manifold.sphereOrientation 3) g) {b : Fin 7} (hb : 4 ≤ b)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (U : Tube K)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUg : ∀ i x, U i x = g (T b x)) :
    (U.corePair 0).sphereLinkingNumber 0 1 = twinWeight b := by
  have hg' := hg.of_equiv ((T.sublink (starAnd b hb)).sublink (Fin.succAboveEmb (Fin.last 3)))
    (Equiv.refl _) fun i x => by fin_cases i <;> rfl
  obtain ⟨β, hβ, he⟩ := IsSurgeryMap.exists_mulVec_eq_single hg' (fun i => hT _) U hU hUg
  have hM : ((L.sublink (starAnd b hb)).linkingMatrix fun i =>
      ((T.sublink (starAnd b hb)).corePair i).sphereLinkingNumber 0 1) =
      !![-1, 1, 1, 0; 1, -2, 0, 0; 1, 0, -3, 0; 0, 0, 0, twinWeight b] := by
    ext i j
    rw [Link.linkingMatrix, Matrix.of_apply]
    split_ifs with hij
    · subst hij
      refine Eq.trans (hw (starAnd b hb i)) ?_
      fin_cases i <;> rfl
    · rw [Link.sphereLinkingNumber_sublink,
        sphereLinkingNumber_of_ne h fun e => hij ((starAnd b hb).injective e)]
      exact adj_starAnd b i j hb hij
  rw [hM] at he
  have h3 := congrFun he 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.last] at h3 hβ
  rw [← h3, hβ, mul_one]

/-- **The surgery on two stars** is the 3-sphere. -/
theorem exists_isSurgeryMap_twoStars (h : IsMeridianTree L twinParent)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hw : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = twinWeight i) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succAboveEmb 0)) 0 1
        (Manifold.sphereOrientation 3) g := by
  -- the first star
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSurgeryMap (Manifold.sphereOrientation 3)
        (T.sublink firstStar) 0 1 (Manifold.sphereOrientation 3) g₁ := by
    refine exists_isSurgeryMap_star (isMeridianTree_sublink h firstStar (by decide)
      fun i hi => ⟨Nat.pos_of_ne_zero hi, ?_⟩) ?_ (fun i => hT _) fun i => ?_
    · revert i; decide
    · obtain ⟨hp, V, hV, hL⟩ := h 1 (by decide)
      obtain ⟨Φ, hΦ, e⟩ := exists_diffeomorph_meridian_greatCircle V hV ⟨_, hp⟩
      exact ⟨Φ, hΦ, fun t => (congrArg Φ (hL t)).trans (e t)⟩
    · refine (hw (firstStar i)).trans ?_
      fin_cases i <;> rfl
  -- the second star, carried along
  have hoff : ∀ i x, T (secondStar i) x ∈ (L.sublink firstStar).complement := fun i x =>
    mem_complement_sublink T (fun j => by revert i j; decide) x
  obtain ⟨K, U, hU, hUg⟩ := exists_orientedTube hg₁ (T.sublink secondStar) (fun i => hT _) hoff
  have hK : ∀ i t, K i t = g₁ (L (secondStar i) t) := fun i t => by
    rw [← U.core, hUg, ← T.core]
    rfl
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSurgeryMap (Manifold.sphereOrientation 3)
        U 0 1 (Manifold.sphereOrientation 3) g₂ := by
    refine exists_isSurgeryMap_star (isMeridianTree_pushed h hg₁ secondStar (by decide)
      (by decide) (fun i hi => ⟨Nat.pos_of_ne_zero hi, ?_⟩) hK) ?_ hU fun i => ?_
    · revert i; decide
    · obtain ⟨K', V, hV, hL⟩ := exists_meridian_pushed h hg₁ (b := 4) (by decide) (by decide)
        (by decide)
      obtain ⟨Φ, hΦ, e⟩ := exists_diffeomorph_meridian_greatCircle V hV 0
      exact ⟨Φ, hΦ, fun t => (congrArg Φ ((hK 0 t).trans (hL t).symm)).trans (e t)⟩
    · let f : Fin 1 ↪ Fin 3 := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
      refine (framing_pushed_secondStar h hT hw hg₁ (b := secondStar i) (by revert i; decide)
        (U.sublink f) (fun _ => hU i) fun _ x => hUg i x).trans ?_
      fin_cases i <;> rfl
  -- both stars
  let f₁ : Fin 3 ↪ Fin 6 := ⟨![0, 1, 2], by decide⟩
  let f₂ : Fin 3 ↪ Fin 6 := ⟨![3, 4, 5], by decide⟩
  have e₁ : ∀ i, Fin.succAboveEmb 0 (f₁ i) = firstStar i := by decide
  have e₂ : ∀ i, Fin.succAboveEmb 0 (f₂ i) = secondStar i := by decide
  have hg₁' := hg₁.of_equiv ((T.sublink (Fin.succAboveEmb 0)).sublink f₁) (Equiv.refl _)
    fun i x => congrArg (fun a => T a x) (e₁ i)
  refine ⟨g₂ ∘ g₁, Export.SphereGluing.isSurgeryMap_of_split f₁ f₂ (by decide) (by decide)
    (fun i x => rfl) (fun j x => ?_) (fun i => hT _) hg₁' hg₂⟩
  exact (hUg j x).trans (congrArg (fun a => g₁ (T a x)) (e₂ j).symm)

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
