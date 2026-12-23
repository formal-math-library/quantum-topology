/-
The levels of two faces are apart.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LevelPlace

/-!
# The levels of two faces are apart

Over the insides of two faces no two levels meet: a leaf and a horizontal part meet only over the
collar of the leaf, which lies in the face of the leaf.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsFace.levelMap_ne`
-/

open Real Set

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {r : ℝ}

/-- A horizontal point over another face is off the levels in a collar. -/
private theorem levelMap_ne_flat {K' : Set (EuclideanSpace ℝ (Fin 2))} (hK : X.IsFace K)
    (hK' : X.IsFace K') (hne : K ≠ K') (hr : r ∈ Ioo 0 outer) {s s' : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hs' : s' ∈ Ioo (-1 : ℝ) 1) {q q' : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ K) (hq' : q' ∈ K') {x : D.crossings} {p t : ℝ}
    (hP : X.IsCollar K q (x, p, t)) (hnot : ∀ P, ¬ X.IsCollar K' q' P) :
    X.levelMap K r s q ≠ X.levelMap K' r s' q' := by
  intro e
  rw [X.levelMap_of_isCollar hP, X.levelMap_of_forall_not hnot] at e
  obtain ⟨-, hp, ht, e₀⟩ := hP
  simp only at hp ht e₀
  have hp1 : |p| < 1 := (abs_le.2 hp).lt_of_ne fun h1 => hK.subset_compl hq (Or.inl
    (e₀ ▸ (X.stripPlane_mem_stateCurves_iff_of_mem x ((abs_le.2 hp).trans (by norm_num))
      (ht.2.trans (by norm_num [reach]))).2 h1))
  have ht1 : 3 / 2 < |t| := ht.1.lt_of_ne fun h1 => hK.subset_compl hq (Or.inr
    (e₀ ▸ mem_iUnion.2 ⟨x, (p, t), ⟨hp, abs_le.1 h1.ge⟩, rfl⟩))
  obtain ⟨e1, e2⟩ := lift_inj.1 e
  rcases levelPoint_cases isHeight_bandProfile hr hs hp ht with ⟨u, hu, htu, hu'⟩ | h
  · rw [levelPoint_fst, hu'] at e1
    have e1' : X.stripPlane x (p, u) = q' := e1
    have hu1 : 3 / 2 < |u| := not_le.1 fun h1 => hK'.subset_compl hq' (Or.inr
      (e1' ▸ mem_iUnion.2 ⟨x, (p, u), ⟨hp, abs_le.1 h1⟩, rfl⟩))
    have hr7 : reach < 7 / 2 := by norm_num [reach]
    have hqK : q' ∈ K := e1' ▸ hK.collar_subset (abs_lt.1 hp1) ⟨ht1, ht.2.trans_lt hr7⟩
      (e₀ ▸ hq) (abs_lt.1 hp1) ⟨hu1, hu.trans_lt hr7⟩ htu
    exact hne (Subset.antisymm
      (hK'.subset_of_meets hK.isConnected.isPreconnected hK.subset_compl ⟨q', hqK, hq'⟩)
      (hK.subset_of_meets hK'.isConnected.isPreconnected hK'.subset_compl ⟨q', hq', hqK⟩))
  · exact (e2 ▸ h.1).not_gt (floor_lt hs')

/-- **The levels of two faces are apart** over their insides. -/
theorem IsFace.levelMap_ne {K' : Set (EuclideanSpace ℝ (Fin 2))} (hK : X.IsFace K)
    (hK' : X.IsFace K') (hne : K ≠ K') (hr : r ∈ Ioo 0 outer) {s s' : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hs' : s' ∈ Ioo (-1 : ℝ) 1) {q q' : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ K) (hq' : q' ∈ K') : X.levelMap K r s q ≠ X.levelMap K' r s' q' := by
  by_cases hc : ∃ P, X.IsCollar K q P <;> by_cases hc' : ∃ P, X.IsCollar K' q' P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := hc
    obtain ⟨⟨y, p', t'⟩, hP'⟩ := hc'
    intro e
    rw [X.levelMap_of_isCollar hP, X.levelMap_of_isCollar hP'] at e
    obtain ⟨-, hp, ht, e₀⟩ := hP
    obtain ⟨-, hp', ht', e₀'⟩ := hP'
    simp only at hp ht e₀ hp' ht' e₀'
    have hb : ∀ {s p t : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → p ∈ Icc (-1 : ℝ) 1 → |t| ∈ Icc (3 / 2) reach →
        |(levelPoint bandProfile r crossingWidth s p t).1| ≤ 2 ∧
          |(levelPoint bandProfile r crossingWidth s p t).2.1| ≤ 2 := fun hs hp ht =>
      ⟨by rw [levelPoint_fst]; exact (abs_le.2 hp).trans one_le_two,
        abs_levelPoint_snd_le hr hs hp ht⟩
    obtain rfl : x = y := by
      by_contra hxy
      have hw : ∀ {z : D.crossings} {P : ℝ × ℝ × ℝ}, |P.1| ≤ 2 → |P.2.1| ≤ 2 →
          X.boxPlane z (P.1, P.2.1) ∈ X.box z '' wide := fun {z P} h1 h2 => by
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨b1, b2⟩ := abs_le.1 h2
        refine ⟨_, ?_, rfl⟩
        simp only [wide, mem_prod, mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact disjoint_left.1 (X.disjoint_box hxy) (hw (hb hs hp ht).1 (hb hs hp ht).2)
        ((lift_inj.1 e).1 ▸ hw (hb hs' hp' ht').1 (hb hs' hp' ht').2)
    have e' := injOn_levelPoint (c := crossingWidth) isHeight_bandProfile hr
      (show (s, p, t) ∈ {x : ℝ × ℝ × ℝ | x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.1 ∈ Icc (-1 : ℝ) 1 ∧
        |x.2.2| ∈ Icc (3 / 2) reach} from ⟨hs, hp, ht⟩)
      (show (s', p', t') ∈ {x : ℝ × ℝ × ℝ | x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.1 ∈ Icc (-1 : ℝ) 1 ∧
        |x.2.2| ∈ Icc (3 / 2) reach} from ⟨hs', hp', ht'⟩)
      (X.boxSpace_inj (hb hs hp ht) (hb hs' hp' ht') e)
    simp only [Prod.mk.injEq] at e'
    obtain ⟨-, rfl, rfl⟩ := e'
    have hqq : q = q' := e₀.symm.trans e₀'
    subst hqq
    exact hne (Subset.antisymm
      (hK'.subset_of_meets hK.isConnected.isPreconnected hK.subset_compl ⟨q, hq, hq'⟩)
      (hK.subset_of_meets hK'.isConnected.isPreconnected hK'.subset_compl ⟨q, hq', hq⟩))
  · obtain ⟨⟨x, p, t⟩, hP⟩ := hc
    exact levelMap_ne_flat hK hK' hne hr hs hs' hq hq' hP fun P h => hc' ⟨P, h⟩
  · obtain ⟨⟨x, p, t⟩, hP⟩ := hc'
    exact (levelMap_ne_flat hK' hK hne.symm hr hs' hs hq' hq hP fun P h => hc ⟨P, h⟩).symm
  · intro e
    rw [X.levelMap_of_forall_not fun P h => hc ⟨P, h⟩,
      X.levelMap_of_forall_not fun P h => hc' ⟨P, h⟩] at e
    obtain ⟨rfl, -⟩ := lift_inj.1 e
    exact hne (Subset.antisymm
      (hK'.subset_of_meets hK.isConnected.isPreconnected hK.subset_compl ⟨q, hq, hq'⟩)
      (hK.subset_of_meets hK'.isConnected.isPreconnected hK'.subset_compl ⟨q, hq', hq⟩))

end SkeinStructure.StateSurface.BoxSystem

end
