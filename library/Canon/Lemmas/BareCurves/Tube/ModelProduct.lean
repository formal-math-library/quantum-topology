/-
Lemmas only: functions of links in the three rings of the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.Model
import Canon.Lemmas.BareCurves.Tube.Product

/-!
# Functions of links in the three rings of the model

## Main results

* `BareCurves.isEmbeddingFamily_modelPart`: the three thickened rings.
* `BareCurves.exists_isSkeinValue_model`: products of functions of links in the three rings.
-/

open Homfly hiding thickening
open Set SkeinCount

noncomputable section

namespace BareCurves

theorem modelRegion_eq : modelRegion = openRing (1 / 4) ∪ (openRing 1 ∪ openRing 4) := by
  ext w
  norm_num [modelRegion, openRing, or_assoc]

theorem modelPart_eq : modelPart = fun j => ⇑(scale (![1 / 4, 1, 4] j)) :=
  rfl

/-- **The three thickened rings** of the model. -/
theorem isEmbeddingFamily_modelPart :
    IsEmbeddingFamily (fun _ => Annulus.region) modelRegion modelPart := by
  rw [modelRegion_eq]
  exact isEmbeddingFamily_rings (by simp [Fin.forall_fin_succ]) (by norm_num [Fin.forall_fin_succ])
    ((isOpen_openRing _).union ((isOpen_openRing _).union (isOpen_openRing _)))
    (by simp [Fin.forall_fin_succ, subset_union_of_subset_right])

/-- **Products of functions of links in the three rings** of the model. -/
theorem exists_isSkeinValue_model {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {a : Fin 3 → Rˣ} {z : R} {g g' : ClosedLink Annulus.region → R}
    {g'' : ClosedLink Annulus.region → V} (hg : IsSkeinValue (fun _ => ()) (fun _ => a 0) z g)
    (hg' : IsSkeinValue (fun _ => ()) (fun _ => a 1) z g')
    (hg'' : IsSkeinValue (fun _ => ()) (fun _ => a 2) z g'') : ∃ Φ : ClosedLink modelRegion → V,
      IsSkeinValue modelIndex a z Φ ∧
      ∀ (D : Fin 3 → ClosedLink Annulus.region) (L : ClosedLink modelRegion),
        L.1.points = (pushUnion modelPart fun j => (D j).1).points →
          Φ L = g (D 0) • g' (D 1) • g'' (D 2) := by
  obtain ⟨h, hh, hhh⟩ := hg''.openRing (by norm_num : (0 : ℝ) < 4)
  obtain ⟨Φ', hΦ', h1⟩ := exists_isSkeinValue_openRing (r := 1) one_pos (isOpen_openRing 4)
    (disjoint_openRing (by norm_num)) (b' := a) (part' := modelIndex) hg' hh
    (fun p hp => by rw [modelIndex, if_neg (by linarith [hp.1]), if_pos (by linarith [hp.2])])
    fun p hp => by rw [modelIndex, if_neg (by linarith [hp.1]), if_neg (by linarith [hp.1])]
  obtain ⟨Φ, hΦ, h2⟩ := exists_isSkeinValue_openRing (r := 1 / 4) (by norm_num)
    ((isOpen_openRing 1).union (isOpen_openRing 4)) (disjoint_union_right.2
      ⟨disjoint_openRing (by norm_num), disjoint_openRing (by norm_num)⟩) (b' := a)
    (part' := modelIndex) hg hΦ' (fun p hp => by rw [modelIndex, if_pos (by linarith [hp.2])])
    fun p hp => rfl
  have hE := isEmbeddingFamily_modelPart
  rw [modelRegion_eq] at hE ⊢
  refine ⟨Φ, hΦ, fun D L hL => ?_⟩
  have h3 := isEmbeddingFamily_openRing (by norm_num : (0 : ℝ) < 4)
  have h4 := isEmbeddingFamily_rings (r := ![1, 4]) (by simp [Fin.forall_fin_two])
    (by norm_num [Fin.forall_fin_two]) ((isOpen_openRing 1).union (isOpen_openRing 4))
    (Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩)
  have h5 : (h3.push fun _ => D 2).1.points = pushPoints (scale 4) '' (D 2).1.points :=
    (h3.points_pushUnion fun _ => (D 2).2).trans (iUnion_const _)
  have h6 : (h4.push ![D 1, D 2]).1.points = pushPoints (scale 1) '' (D 1).1.points ∪
      pushPoints (scale 4) '' (D 2).1.points := by
    refine (h4.points_pushUnion fun i => (![D 1, D 2] i).2).trans ?_
    ext q
    simp [Fin.exists_fin_two]
  rw [h2 (D 0) (h4.push ![D 1, D 2]) L, h1 (D 1) (h3.push fun _ => D 2) _ (by rw [h6, h5]),
    hhh (D 2) _ h5]
  rw [hL, hE.points_pushUnion fun j => (D j).2, h6]
  ext q
  simp [Fin.exists_fin_succ, modelPart_eq]

end BareCurves
