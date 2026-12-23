/-
Spheres with long circles of a wall.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.CircleSphere
import Canon.Lemmas.FurtherTheory.RTDefect.PiercedSphere
import Canon.Lemmas.FurtherTheory.RTDefect.SphereClasses
import Canon.Lemmas.Supplements.RTDefect.RealisedTables
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso

/-!
# Spheres with long circles of a wall

A wall can run around a sphere in a circle of edges of any length.

## Main results

* `AdditionalLemmas.RTDefect.exists_wallCircle`: the sphere with this circle.
-/

open Finset DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open Supplements (IsRealisable)

noncomputable section

universe u

namespace AdditionalLemmas.RTDefect

/-- A circle of edges that is a whole stratum can be made longer. -/
theorem exists_stratum_circle {L : Fin 4 → Type u} {K : StratifiedComplex L 1}
    (hK : IsRealisable K) {y : Σ i, L i} {p q w : ℕ} (hn : [p, q, w].Nodup)
    (h : Cycle.Chain (fun a b => {a, b} ∈ K.faces) ([p, q, w] : List ℕ))
    (hy : ∀ u ∈ K.faces, K.label u = some y ↔ ∀ v ∈ u, v ∈ [p, q, w]) (m : ℕ) :
    ∃ (S : StratifiedComplex L 1) (l : List ℕ), Equivalent K S ∧ IsRealisable S ∧
      l.length = m + 3 ∧ l.Nodup ∧ Cycle.Chain (fun a b => {a, b} ∈ S.faces) (l : Cycle ℕ) ∧
      ∀ u ∈ S.faces, S.label u = some y ↔ ∀ v ∈ u, v ∈ l := by
  induction m with
  | zero => exact ⟨K, _, equivalence_equivalent.refl K, hK, rfl, hn, h, hy⟩
  | succ m ih =>
    obtain ⟨S, l, hS, hR, hl, hn', hc, hy'⟩ := ih
    match l, hl with
    | a :: b :: l, hl =>
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (S.vertexFinset ∪ (a :: b :: l).toFinset)
      rw [mem_union, not_or, mem_vertexFinset, List.mem_toFinset] at hz
      have hab : a ≠ b := fun e => (List.nodup_cons.1 hn').1 (e ▸ List.mem_cons_self)
      have he : {a, b} ∈ S.faces :=
        (List.isChain_cons_cons.1 ((Cycle.chain_coe_cons _ _ _).1 hc)).1
      refine ⟨S.starEdge a b z, a :: z :: b :: l,
        equivalence_equivalent.trans hS ⟨isoStarEdge hab hz.1 he⟩, hR.starEdge hab hz.1 he,
        by simpa using hl,
        (List.Perm.swap a z (b :: l)).nodup_iff.1 (List.nodup_cons.2 ⟨hz.2, hn'⟩),
        chain_starEdge (List.ne_nil_of_length_eq_add_one (n := m) (by simpa using hl))
          (List.nodup_cons.2 ⟨hz.2, hn'⟩) hc, fun u hu => ?_⟩
      rw [mem_faces_starEdge] at hu
      rw [label_starEdge, starLabel, if_neg hu.1, hy' _ hu.2]
      by_cases hzu : z ∈ u
      · simp only [starParent, if_pos hzu]
        grind
      · rw [starParent_of_notMem hzu]
        grind

variable {D : DefectTQFT.DefectData.{u} 3} {x : D.Label 2} {a b : D.Label 3}

/-- Around a sphere a wall can run in a circle of edges of any length. -/
theorem exists_wallCircle (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (m : ℕ) :
    ∃ (S : StratifiedComplex D.Label 1) (l : List ℕ), IsDefectSphere D.adjacency (i := 0) S ∧
      IsRealisable S ∧ l.length = m + 3 ∧ l.Nodup ∧ Cycle.Chain (fun a b => {a, b} ∈ S.faces) (l : Cycle ℕ) ∧
      (∀ u ∈ S.faces, S.label u = some ⟨2, x⟩ ↔ ∀ v ∈ u, v ∈ l) ∧
      ∀ y, (∃ u, S.label u = some y) ↔ y = ⟨2, x⟩ ∨ y = ⟨3, a⟩ ∨ y = ⟨3, b⟩ := by
  let K := bipyramid.mapLabel (shadeMap x a b)
  have hK (u : Finset ℕ) : K.label u = (coneShade u).map fun y => ⟨y.1, shadeMap x a b y.1 y.2⟩ :=
    rfl
  have hface {u : Finset ℕ} : u ∈ K.faces ↔ (coneShade u).isSome := by
    rw [mem_faces, hK, Option.isSome_map]
  obtain ⟨S, l, hS, hR, hl, hn, hc, hy⟩ := exists_stratum_circle (K := K)
    ((Supplements.isRealisable_of_table hasSigns_bipyramid liesIn_bipyramid 8 6 (2 * ·) le_rfl
      (by decide +kernel)).mapLabel _) (y := ⟨2, x⟩) (p := 0)
    (q := 2) (w := 4) (by decide) ((Cycle.chain_coe_cons _ _ _).2 (.cons_cons (hface.2 (by decide))
      (.cons_cons (hface.2 (by decide)) (.cons_cons (hface.2 (by decide)) (.singleton _)))))
    (fun u hu => by
      have h := isSome_coneShade.1 (hface.1 hu)
      rw [hK, coneShade, if_pos h]
      have hsub : u ⊆ {0, 2, 4} ↔ ∀ v ∈ u, v ∈ [0, 2, 4] := by simp [subset_iff]
      split_ifs with h'
      · exact iff_of_true rfl (hsub.1 h')
      · exact iff_of_false (fun e => absurd (congrArg (fun y : Σ i, D.Label i => (y.1 : ℕ))
          (Option.some.inj e)) (show ¬ (3 : ℕ) = 2 by decide)) (mt hsub.2 h')) m
  refine ⟨S, l, FurtherNotions.DefectData.isDefectSphere_of_equivalent hS
    (isDefectSphere_bipyramid hx), hR, hl, hn, hc, hy, fun y => ?_⟩
  have hKS : (∃ u, S.label u = some y) ↔ ∃ u, K.label u = some y :=
    ⟨Equivalent.exists_label (equivalence_equivalent.symm hS), Equivalent.exists_label hS⟩
  rw [hKS]
  constructor
  · rintro ⟨u, hu⟩
    rw [hK, coneShade] at hu
    split_ifs at hu with h₁ h₂
    · exact .inl (Option.some.inj hu).symm
    · by_cases h₃ : 6 ∈ u
      · exact .inr (.inr ((Option.some.inj hu).symm.trans (by simp [h₃, shadeMap])))
      · exact .inr (.inl ((Option.some.inj hu).symm.trans (by simp [h₃, shadeMap])))
    · cases hu
  · rintro (rfl | rfl | rfl)
    exacts [⟨{0}, rfl⟩, ⟨{8}, rfl⟩, ⟨{6}, rfl⟩]

end AdditionalLemmas.RTDefect

end
