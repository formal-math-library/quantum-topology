/-
Words in the half twist and the turns of the holes of the pair of pants are decided by numbers.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.PantsConj
import Canon.Lemmas.AdditionalLemmas.Lego.HalfTwistRelations
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsTwists

/-!
# Words and numbers of turns

A chart of the pair of pants followed by a word in the half twist and the full turns of the holes is
another chart.  If its standard seams make the same numbers of turns, the word is trivial.

## Main results

* `AdditionalLemmas.Lego.hasTurns_comp_halfTwistHomeo`, `AdditionalLemmas.Lego.hasTurns_comp_holeTurn`: the
  letters.
* `AdditionalLemmas.Lego.eq_one_of_hasTurns`: the theorem.
-/

open scoped Manifold
open Surface hiding holeCentre
open Metric Set Complex Surface.Planar Surface.PantsModel FurtherNotions.LegoGraph
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {φ ψ : ℂ → Pants} {v u : Fin 3 → ℤ} {k : Fin 3}

/-- The standard seams of a chart. -/
def chartSeams (φ : ℂ → Pants) : Set (Set Pants) :=
  (fun s => φ '' s) '' standardSeams

/-- The seams are those of a symmetry. -/
theorem chartSeams_eq {R : Pants ≃ₜ Pants} (h : ∀ z ∈ holedDisc 2 pantsHoles, φ z = R (lift z)) :
    chartSeams φ = seamImages R := by
  refine image_congr fun s hs => ?_
  rw [← image_comp]
  exact image_congr fun z hz =>
    h z (mem_carrier_iff.1 ((seams_subset isPantsSeams_standardSeams hs).1 hz))

/-- The numbers of turns of a chart exist. -/
theorem exists_hasTurns (hφ : IsPantsChart φ) : ∃ v, HasTurns (chartSeams φ) v := by
  obtain ⟨R, hR, h⟩ := exists_isSymmetry hφ
  rw [chartSeams_eq h]
  exact hR.exists_hasTurns

/-- The numbers of turns of a chart are unique. -/
theorem hasTurns_unique (hφ : IsPantsChart φ) (hv : HasTurns (chartSeams φ) v)
    (hu : HasTurns (chartSeams φ) u) : v = u := by
  obtain ⟨R, hR, h⟩ := exists_isSymmetry hφ
  rw [chartSeams_eq h] at hv hu
  exact hR.hasTurns_unique hv hu

/-- The group of words. -/
def pantsWords : Subgroup (ℂ ≃ₜ ℂ) :=
  Subgroup.closure {halfTwistHomeo, holeTurn (-1) (2 * Real.pi), holeTurn 1 (2 * Real.pi)}

/-- The words are those of the model with two holes. -/
theorem map_pantsConj : (Subgroup.closure (elementaryHomeos 2)).map pantsConj = pantsWords := by
  have h0 : pantsConj (holeTwist 2 0) = holeTurn (-1) (2 * Real.pi) := by
    rw [pantsConj_holeTwist two_pos, show holeCentre 2 0 = -1 by norm_num [holeCentre]]
    rfl
  have h1 : pantsConj (holeTwist 2 1) = holeTurn 1 (2 * Real.pi) := by
    rw [pantsConj_holeTwist one_lt_two, show holeCentre 2 1 = 1 by norm_num [holeCentre]]
    rfl
  have he : elementaryHomeos 2 = {adjacentTwist 2 0, holeTwist 2 0, holeTwist 2 1} := by
    ext g
    simp only [elementaryHomeos, mem_union, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact .inl (by rw [show i = 0 by omega])
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [.inl ⟨0, by norm_num, rfl⟩, .inr ⟨0, by norm_num, rfl⟩, .inr ⟨1, by norm_num, rfl⟩]
  rw [MonoidHom.map_closure, he, image_insert_eq, image_insert_eq, image_singleton,
    pantsConj_adjacentTwist, h0, h1, pantsWords]

/-- A chart after a word is a chart. -/
theorem isPantsChart_comp (hφ : IsPantsChart φ) {w : ℂ ≃ₜ ℂ} (hw : w ∈ pantsWords) :
    IsPantsChart (φ ∘ w) := by
  rw [← map_pantsConj] at hw
  obtain ⟨g, hg, rfl⟩ := hw
  exact (isPieceChart_comp_pantsConj hφ (isModelHomeo_of_mem_closure le_rfl hg)).1

/-- **The half twist** adds a turn to the arc off the outer circle. -/
theorem hasTurns_comp_halfTwistHomeo (hφ : IsPantsChart φ) (hk : φ outerPoint = lift (corner k))
    (hv : HasTurns (chartSeams φ) v) :
    HasTurns (chartSeams (φ ∘ halfTwistHomeo)) (v + Pi.single k 1) := by
  obtain ⟨R, hR, h⟩ := exists_isSymmetry hφ
  obtain ⟨H, hH, hHt⟩ := exists_halfTurn
  rw [chartSeams_eq h] at hv
  have ho : outerPoint ∈ holedDisc 2 pantsHoles := mem_carrier_iff.1 (corner_mem 1)
  rw [chartSeams_eq (R := R * H) fun z hz => ?_]
  · exact hR.hasTurns_mul_halfTurn hH hHt ((h _ ho).symm.trans hk) hv
  · have hm : halfTwist z ∈ holedDisc 2 pantsHoles := by
      have := (pantsConj_mem_iff
        (isModelHomeo_adjacentTwist (k := 2) (i := 0) (by norm_num)) z).1.2 hz
      rwa [pantsConj_adjacentTwist] at this
    exact (h _ hm).trans (congrArg R (hHt z hz).symm)

/-- **The turn of a hole** takes a turn from the two arcs which end on it. -/
theorem hasTurns_comp_holeTurn (hφ : IsPantsChart φ) {i : Fin 3} {a : ℂ}
    (ha : a = -1 ∨ a = 1) (hi : corner i = a - I / 2) (hk : φ (corner i) = lift (corner k))
    (hv : HasTurns (chartSeams φ) v) :
    HasTurns (chartSeams (φ ∘ holeTurn a (2 * Real.pi))) (v - (1 - Pi.single k 1)) := by
  have hw : holeTurn a (2 * Real.pi) ∈ pantsWords :=
    Subgroup.subset_closure (by rcases ha with rfl | rfl <;> simp)
  have hψ := isPantsChart_comp hφ hw
  obtain ⟨u, hu⟩ := exists_hasTurns hψ
  have hC : sphere a (1 / 2) ∈ circles 2 pantsHoles := by
    rcases ha with rfl | rfl <;> simp [circles, pantsHoles]
  have hb := (hφ.2.2.2.2.1 _ hC).2.resolve_left (notMem_empty _)
  obtain ⟨t, ht, ht', -, c, hc, hcase⟩ := exists_collarTwist hφ (a := a) (r := 1 / 2) (s := 3 / 5)
    (by norm_num) (by norm_num) (.inl rfl) hC (collar_subset ha) (.inr hb)
  have hd : lift (corner k) ∈ φ '' sphere a (1 / 2) :=
    ⟨corner i, by simp [hi, mem_sphere_iff_norm], hk⟩
  have hcd : CoboundAnnulus c (φ '' sphere a (1 / 2)) := by
    rcases hcase with ⟨rfl, h⟩ | h
    · obtain ⟨x, hx, e⟩ := hb
      exact (disjoint_left.1 h (e ▸ mem_connectedComponentIn hx) hx).elim
    · exact h.2
  have h := hu.image_twist hb hd hcd hc
  have e : (fun A => (t : Pants ≃ₜ Pants) '' A) '' chartSeams (φ ∘ holeTurn a (2 * Real.pi)) =
      chartSeams φ := by
    rw [chartSeams, image_image]
    refine image_congr fun s hs => ?_
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hz' := mem_carrier_iff.1 ((seams_subset isPantsSeams_standardSeams hs).1 hz)
    exact ((t : Pants ≃ₜ Pants).symm_apply_eq.1 (ht' z hz')).symm
  rw [e] at h
  rwa [hasTurns_unique hφ hv h, add_sub_cancel_right]

/-- Powers of a word add up. -/
theorem hasTurns_comp_zpow {w : ℂ ≃ₜ ℂ} {d : Fin 3 → ℤ} {P : (ℂ → Pants) → Prop}
    (hP : ∀ {φ}, P φ → IsPantsChart φ) (hw : ∀ {φ}, P φ → P (φ ∘ w))
    (hw' : ∀ {φ}, P φ → P (φ ∘ w.symm))
    (h : ∀ {φ v}, P φ → HasTurns (chartSeams φ) v → HasTurns (chartSeams (φ ∘ w)) (v + d)) (n : ℤ)
    (hφ : P φ) (hv : HasTurns (chartSeams φ) v) :
    P (φ ∘ (w ^ n : ℂ ≃ₜ ℂ)) ∧ HasTurns (chartSeams (φ ∘ (w ^ n : ℂ ≃ₜ ℂ))) (v + n • d) := by
  have hinv : ∀ {φ v}, P φ → HasTurns (chartSeams φ) v →
      HasTurns (chartSeams (φ ∘ w.symm)) (v - d) := fun {φ v} hφ hv => by
    obtain ⟨u, hu⟩ := exists_hasTurns (hP (hw' hφ))
    have h1 := h (hw' hφ) hu
    have e : (φ ∘ w.symm) ∘ w = φ := funext fun z => congrArg φ (w.symm_apply_apply z)
    rw [e] at h1
    rwa [hasTurns_unique (hP hφ) hv h1, add_sub_cancel_right]
  induction n with
  | zero =>
    rw [zpow_zero, zero_smul, add_zero]
    exact ⟨hφ, hv⟩
  | succ n ih =>
    rw [zpow_add_one, add_smul, one_smul, ← add_assoc]
    exact ⟨hw ih.1, h ih.1 ih.2⟩
  | pred n ih =>
    rw [zpow_sub_one, sub_smul, one_smul, ← add_sub_assoc]
    exact ⟨hw' ih.1, hinv ih.1 ih.2⟩

/-- Full turns of the holes fix the lowest points. -/
theorem holeTurn_corner {a : ℂ} (ha : a = -1 ∨ a = 1) (m : Fin 3) :
    holeTurn a (2 * Real.pi) (corner m) = corner m := by
  refine turn_eq_self (by norm_num) Circle.exp_two_pi ?_
  by_contra h
  push Not at h
  refine (vertices_subset (range_corner ▸ mem_range_self m)).2 (inner_eq ▸ collar_subset ha
    ⟨⟨h.1.le, h.2.le⟩, fun h' => h.1.ne' (mem_sphere_iff_norm.1 h')⟩)

/-- **Words are decided by numbers of turns.**  A word which does not change the numbers is trivial.
-/
theorem eq_one_of_hasTurns (hφ : IsPantsChart φ) {w : ℂ ≃ₜ ℂ} (hw : w ∈ pantsWords)
    (hv : HasTurns (chartSeams φ) v) (hv' : HasTurns (chartSeams (φ ∘ w)) v) : w = 1 := by
  obtain ⟨n, i, j, rfl⟩ := exists_pantsNormalForm hw
  have hlabel : ∀ {φ}, IsPantsChart φ → ∃ π : Equiv.Perm (Fin 3), ∀ m,
      φ (corner m) = lift (corner (π m)) := fun hφ => by
    obtain ⟨R, hR, h⟩ := exists_isSymmetry hφ
    obtain ⟨π, hπ⟩ := hR.corners
    exact ⟨π, fun m => (h _ (mem_carrier_iff.1 (corner_mem m))).trans (hπ m)⟩
  obtain ⟨π, hπ⟩ := hlabel hφ
  have hσ : halfTwistHomeo ∈ pantsWords := Subgroup.subset_closure (by simp)
  have ho : halfTwistHomeo outerPoint = outerPoint := halfTwist_outerPoint
  obtain ⟨⟨h1, ho1⟩, hv1⟩ := hasTurns_comp_zpow (w := halfTwistHomeo) (d := Pi.single (π 1) 1)
    (P := fun φ => IsPantsChart φ ∧ φ outerPoint = lift (corner (π 1))) (fun h => h.1)
    (fun h => ⟨isPantsChart_comp h.1 hσ, (congrArg _ ho).trans h.2⟩)
    (fun h => ⟨isPantsChart_comp h.1 (inv_mem hσ), (congrArg _
      (halfTwistHomeo.symm_apply_eq.2 ho.symm)).trans h.2⟩)
    (fun h hv => hasTurns_comp_halfTwistHomeo h.1 h.2 hv) n ⟨hφ, hπ 1⟩ hv
  obtain ⟨ρ, hρ⟩ := hlabel h1
  have hturn : ∀ {a : ℂ} {m : Fin 3}, a = -1 ∨ a = 1 → corner m = a - I / 2 → ∀ {φ v} (i : ℤ),
      (IsPantsChart φ ∧ ∀ m, φ (corner m) = lift (corner (ρ m))) → HasTurns (chartSeams φ) v →
        (IsPantsChart (φ ∘ (holeTurn a (2 * Real.pi) ^ i : ℂ ≃ₜ ℂ)) ∧
          ∀ m, (φ ∘ (holeTurn a (2 * Real.pi) ^ i : ℂ ≃ₜ ℂ)) (corner m) = lift (corner (ρ m))) ∧
        HasTurns (chartSeams (φ ∘ (holeTurn a (2 * Real.pi) ^ i : ℂ ≃ₜ ℂ)))
          (v + i • -(1 - Pi.single (ρ m) 1)) := fun {a m} ha hm {φ v} i hφ hv => by
    have hw : holeTurn a (2 * Real.pi) ∈ pantsWords :=
      Subgroup.subset_closure (by rcases ha with rfl | rfl <;> simp)
    exact hasTurns_comp_zpow
      (P := fun φ => IsPantsChart φ ∧ ∀ m, φ (corner m) = lift (corner (ρ m)))
      (fun h => h.1) (fun h => ⟨isPantsChart_comp h.1 hw, fun m =>
        (congrArg _ (holeTurn_corner ha m)).trans (h.2 m)⟩)
      (fun h => ⟨isPantsChart_comp h.1 (inv_mem hw), fun m => (congrArg _
        ((holeTurn a (2 * Real.pi)).symm_apply_eq.2 (holeTurn_corner ha m).symm)).trans (h.2 m)⟩)
      (fun h hv => by
        rw [← sub_eq_add_neg]
        exact hasTurns_comp_holeTurn h.1 ha hm (h.2 m) hv) i hφ hv
  obtain ⟨h2, hv2⟩ := hturn (m := 0) (.inl rfl) rfl i ⟨h1, hρ⟩ hv1
  obtain ⟨h3, hv3⟩ := hturn (m := 2) (.inr rfl) rfl j h2 hv2
  have e := hasTurns_unique h3.1 hv3 hv'
  have hk : π 1 = ρ 1 := corner_injective
    (injOn_lift (corner_mem _) (corner_mem _) (ho1.symm.trans (hρ 1)))
  have hne : ∀ {x y : Fin 3}, x ≠ y → ρ x ≠ ρ y := ρ.injective.ne
  have ej : j = 0 := by simpa [hk, hne] using congrFun e (ρ 0)
  have ei : i = 0 := by simpa [hk, hne] using congrFun e (ρ 2)
  have en : n = 0 := by simpa [hk, hne, ei, ej] using congrFun e (ρ 1)
  simp [en, ei, ej]

end AdditionalLemmas.Lego
