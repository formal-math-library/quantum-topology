/-
Pictures from strings between the places of a record.
-/
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Diameter
import Canon.Lemmas.BarNatan.ArcPicture.Labels
import Canon.Lemmas.BarNatan.ArcPicture.Places

/-!
# Pictures from strings

The places of a record, of which every closed arc has two on a hole of its own, are joined by
strings.  When the holes of the closed arcs are filled again, the strings become the arcs of a
picture, those of the closed arcs being closed by diameters of these holes.

## Main definitions and results

* `BarNatan.endAngle`: equally spaced marked points.
* `BarNatan.HoledDisc.IsStrung.exists_arcPicture`: the picture.
-/

open Set Metric Jordan Equiv
open scoped Real

noncomputable section

namespace BarNatan

section Angles

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-- The angles of equally spaced marked points, at the base points of the circles one of them being
left out. -/
def endAngle : ArcEnd ι ks k → ℝ
  | Sum.inl q => 2 * π * ((q : ℕ) + 1) / (k + 1)
  | Sum.inr y => 2 * π * ((y.2 : ℕ) + 1) / (ks y.1 + 1)

theorem endAngle_mem (x : ArcEnd ι ks k) : endAngle x ∈ Ioo 0 (2 * π) := by
  have h : ∀ {n : ℕ} (q : Fin n), 2 * π * ((q : ℕ) + 1) / (n + 1) ∈ Ioo 0 (2 * π) := fun {n} q => by
    have hq : ((q : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast q.2
    have hp := Real.two_pi_pos
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) hp
  rcases x with q | y
  exacts [h q, h y.2]

theorem strictMono_endAngle (n : ℕ) :
    StrictMono fun q : Fin n => 2 * π * ((q : ℕ) + 1) / ((n : ℝ) + 1) := fun q q' h => by
  have h' : ((q : ℕ) : ℝ) < (q' : ℕ) := by exact_mod_cast h
  have hp := Real.two_pi_pos
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hp) (by positivity)

end Angles

namespace HoledDisc

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {c : PlanarArcCode ι ks k}
  (H : HoledDisc (ι ⊕ Fin c.toArcDiagram.loops)) (M : ℕ)

/-- The circles at the places of the marked points. -/
theorem along_placeOf (x : ArcEnd ι ks k) (t : ℝ) :
    H.along (c.placeOf x).1 (place c.numPlaces M (Fin.last M, c.placeOf x) - t) =
      H.fill.point (ArcDiagram.circle x) (endAngle x - sense (ArcDiagram.circle x) * t) := by
  rw [fill_point, place_last]
  rcases x with q | y
  · have h₁ : ((c.placeOf (Sum.inl q)).2 : ℕ) + (q + 1) = k + 1 := by
      change (q.rev : ℕ) + 1 + (q + 1) = k + 1
      rw [Fin.val_rev]
      omega
    have h₂ : (((c.placeOf (Sum.inl q)).2 : ℕ) : ℝ) + ((q : ℕ) + 1) = k + 1 := by exact_mod_cast h₁
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    refine H.point_eq_point_iff.2 ⟨-1, ?_⟩
    change -1 * (2 * π * ((c.placeOf (Sum.inl q)).2 : ℕ) / ((k : ℝ) + 1) - t) =
      2 * π * ((q : ℕ) + 1) / (k + 1) - -1 * t + (-1 : ℤ) * (2 * π)
    field_simp
    push_cast
    linear_combination -2 * π * h₂
  · change H.point _ (1 * (2 * π * ((y.2 + 1 : ℕ) : ℝ) / ((ks y.1 : ℝ) + 1) - t)) =
      H.point _ (2 * π * ((y.2 : ℕ) + 1) / (ks y.1 + 1) - 1 * t)
    rw [one_mul, one_mul, Nat.cast_add_one]
    rfl

/-- The two places on the hole of a closed arc are opposite. -/
theorem along_hole (l : Fin c.toArcDiagram.loops) (j : Fin 2) (t : ℝ) :
    H.along (some (Sum.inr l)) (place c.numPlaces M (Fin.last M, ⟨some (Sum.inr l), j⟩) - t) =
      H.point (some (Sum.inr l)) (j * π - t) := by
  rw [place_last]
  change H.point _ (1 * (2 * π * (j : ℕ) / ((1 : ℕ) + 1) - t)) = _
  congr 1
  push_cast
  ring

variable {H M} {β : Perm (Fin (M + 1) × Σ d, Fin (c.numPlaces d + 1))}
  {A : (Fin (M + 1) × Σ d, Fin (c.numPlaces d + 1)) → Set ℂ}

/-- A string meets the circles and the holes in its ends. -/
theorem IsStrung.eq_or_eq_of_mem_plate {ι : Type} {H : HoledDisc ι} {D : Type*} {v : D → Option ι}
    {φ : D → ℝ} {β : Perm D} {A : D → Set ℂ} (h : H.IsStrung v φ β A) {d : D} {c : Option ι} {z : ℂ}
    (hz : z ∈ A d) (hc : z ∈ H.plate c) : c = v d ∨ c = v (β d) := by
  by_contra hne
  refine (H.mem_inner_iff.1 (h.inner d ⟨hz, ?_⟩)).2 c hc
  rintro (rfl | rfl)
  · exact hne (Or.inl (H.eq_of_mem_plate hc (H.range_subset_plate _ (H.along_mem_range _ _))))
  · exact hne (Or.inr (H.eq_of_mem_plate hc (H.range_subset_plate _ (H.along_mem_range _ _))))

/-- The string of a closed arc joins opposite points of its hole. -/
theorem IsStrung.isArc_hole (h : H.IsStrung (fun d => d.2.1) (place c.numPlaces M) β A)
    {l : Fin c.toArcDiagram.loops}
    (hl : β (Fin.last M, ⟨some (Sum.inr l), 0⟩) = (Fin.last M, ⟨some (Sum.inr l), 1⟩)) :
    IsArc (A (Fin.last M, ⟨some (Sum.inr l), 0⟩)) (H.point (some (Sum.inr l)) 0)
        (H.point (some (Sum.inr l)) π) ∧
      A (Fin.last M, ⟨some (Sum.inr l), 0⟩) \ {H.point (some (Sum.inr l)) 0,
        H.point (some (Sum.inr l)) π} ⊆ H.inner := by
  have h₀ := H.along_hole M l 0 0
  have h₁ := H.along_hole M l 1 0
  have h₂ := h.isArc (Fin.last M, ⟨some (Sum.inr l), 0⟩)
  have h₃ := h.inner (Fin.last M, ⟨some (Sum.inr l), 0⟩)
  simp only [sub_zero, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul,
    one_mul] at h₀ h₁
  rw [hl] at h₂ h₃
  rw [← h₀, ← h₁]
  exact ⟨h₂ fun e => Fin.zero_ne_one (n := 0)
    (eq_of_heq (Sigma.mk.inj (Prod.ext_iff.1 e).2).2).symm, h₃⟩

/-- **The picture of a system of strings.**  The holes of the closed arcs are filled again. -/
theorem IsStrung.exists_arcPicture (h : H.IsStrung (fun d => d.2.1) (place c.numPlaces M) β A)
    (hx : ∀ x, β (Fin.last M, c.placeOf x) = (Fin.last M, c.placeOf (c.toArcDiagram.pair x)))
    (hl : ∀ l, β (Fin.last M, ⟨some (Sum.inr l), 0⟩) = (Fin.last M, ⟨some (Sum.inr l), 1⟩)) :
    ∃ P : ArcPicture ι ks k, P.toHoledDisc = H.fill ∧ P.angle = endAngle ∧
      P.arcs = (range fun x => A (Fin.last M, c.placeOf x)) ∪
        (range fun l => A (Fin.last M, ⟨some (Sum.inr l), 0⟩) ∪ H.diameter (Sum.inr l)) ∧
      (∀ x, IsArc (A (Fin.last M, c.placeOf x)) (P.mark x) (P.mark (c.toArcDiagram.pair x))) ∧
      BijOn (fun l => A (Fin.last M, ⟨some (Sum.inr l), 0⟩) ∪ H.diameter (Sum.inr l)) univ
        {A ∈ P.arcs | IsJordanCurve A} := by
  have hv : ∀ x l, (c.placeOf x).1 ≠ some (Sum.inr l) := fun x l => by
    cases x <;> simp [PlanarArcCode.placeOf]
  have hm : ∀ x, H.along (c.placeOf x).1 (place c.numPlaces M (Fin.last M, c.placeOf x)) =
      H.fill.point (ArcDiagram.circle x) (endAngle x) := fun x => by
    simpa using H.along_placeOf M x 0
  have hmA : ∀ x, IsArc (A (Fin.last M, c.placeOf x))
      (H.fill.point (ArcDiagram.circle x) (endAngle x))
      (H.fill.point (ArcDiagram.circle (c.toArcDiagram.pair x))
        (endAngle (c.toArcDiagram.pair x))) := fun x => by
    have h₁ := h.isArc (Fin.last M, c.placeOf x) fun e => c.toArcDiagram.pair_ne x
      (Sum.inl_injective (c.allPlaces.injective (Prod.ext_iff.1 ((hx x).symm.trans e)).2))
    rw [hx] at h₁
    rwa [← hm, ← hm]
  have hsA := fun l => h.isArc_hole (hl l)
  have hsJ := fun l => isJordanCurve_union_diameter (hsA l).1 (hsA l).2
  have hmd : ∀ x l, Disjoint (A (Fin.last M, c.placeOf x))
      (A (Fin.last M, ⟨some (Sum.inr l), 0⟩) ∪ H.diameter (Sum.inr l)) := fun x l => by
    refine disjoint_union_right.2 ⟨h.disjoint _ _ (fun e => ?_) fun e => ?_,
      disjoint_left.2 fun z hz hz' => ?_⟩
    · exact hv x l (congrArg (fun d => d.2.1) e).symm
    · rw [hx] at e
      exact hv _ l (congrArg (fun d => d.2.1) e).symm
    · rcases h.eq_or_eq_of_mem_plate hz (H.diameter_subset _ hz') with e | e
      · exact hv x l e.symm
      · rw [hx] at e
        exact hv _ l e.symm
  have hjd : ∀ l l', l ≠ l' →
      Disjoint (A (Fin.last M, ⟨some (Sum.inr l), 0⟩) ∪ H.diameter (Sum.inr l))
        (A (Fin.last M, ⟨some (Sum.inr l'), 0⟩) ∪ H.diameter (Sum.inr l')) := by
    have hne' : ∀ l l', l ≠ l' → some (Sum.inr l : ι ⊕ Fin c.toArcDiagram.loops) ≠
        some (Sum.inr l') := fun l l' hne e => hne (Sum.inr_injective (Option.some_injective _ e))
    have hsd : ∀ l l', l ≠ l' → Disjoint (A (Fin.last M, ⟨some (Sum.inr l), 0⟩))
        (H.diameter (Sum.inr l')) := fun l l' hne => disjoint_left.2 fun z hz hz' => by
      have h₁ := h.eq_or_eq_of_mem_plate hz (H.diameter_subset _ hz')
      rw [hl, or_self] at h₁
      exact hne' l l' hne h₁.symm
    refine fun l l' hne => disjoint_union_left.2 ⟨disjoint_union_right.2
      ⟨h.disjoint _ _ (fun e => ?_) fun e => ?_, hsd l l' hne⟩, disjoint_union_right.2
        ⟨(hsd l' l hne.symm).symm, disjoint_left.2 fun z hz hz' => hne' l l' hne
          (H.eq_of_mem_plate (H.diameter_subset _ hz) (H.diameter_subset _ hz'))⟩⟩
    · exact hne' l l' hne (congrArg (fun d => d.2.1) e).symm
    · rw [hl] at e
      exact hne' l l' hne (congrArg (fun d => d.2.1) e).symm
  refine ⟨{
    toHoledDisc := H.fill
    angle := endAngle
    angle_mem := endAngle_mem
    angle_outer := strictMono_endAngle k
    angle_hole i := strictMono_endAngle (ks i)
    arcs := (range fun x => A (Fin.last M, c.placeOf x)) ∪
      (range fun l => A (Fin.last M, ⟨some (Sum.inr l), 0⟩) ∪ H.diameter (Sum.inr l))
    finite_arcs := (finite_range _).union (finite_range _)
    disjoint_arcs := ?_
    closed_or_ends := ?_
    exists_arc := fun x => ⟨_, Or.inl ⟨x, rfl⟩, (hmA x).left_mem⟩ }, rfl, rfl, rfl, hmA,
    fun l _ => ⟨Or.inr ⟨l, rfl⟩, hsJ l⟩, fun l _ l' _ e => ?_, ?_⟩
  · rintro _ (⟨x, rfl⟩ | ⟨l, rfl⟩) _ (⟨y, rfl⟩ | ⟨l', rfl⟩) hne
    · exact h.disjoint _ _ (fun e => hne (congrArg A e.symm)) fun e => hne (by
        dsimp only
        rw [e, h.flip])
    · exact hmd x l'
    · exact (hmd y l).symm
    · exact hjd l l' fun e => hne (by rw [e])
  · rintro _ (⟨x, rfl⟩ | ⟨l, rfl⟩)
    · refine Or.inr ⟨x, c.toArcDiagram.pair x, hmA x, ?_⟩
      have h₁ := h.inner (Fin.last M, c.placeOf x)
      rw [hx] at h₁
      rw [← hm, ← hm]
      exact h₁.trans H.inner_subset_fill
    · refine Or.inl ⟨hsJ l, union_subset (fun z hz => ?_)
        ((H.diameter_subset _).trans (H.plate_subset_fill_inner l))⟩
      by_cases hz' : z ∈ H.plate (some (Sum.inr l))
      · exact H.plate_subset_fill_inner l hz'
      · refine H.inner_subset_fill ((hsA l).2 ⟨hz, ?_⟩)
        rintro (rfl | rfl)
        exacts [hz' (H.diameter_subset _ (H.isArc_diameter _).right_mem),
          hz' (H.diameter_subset _ (H.isArc_diameter _).left_mem)]
  · by_contra hne
    exact (hjd l l' hne).ne_of_mem (Or.inl (hsA l).1.left_mem)
      (e.subset (Or.inl (hsA l).1.left_mem)) rfl
  · rintro _ ⟨⟨x, rfl⟩ | ⟨l, rfl⟩, hJ⟩
    exacts [absurd (hmA x) (hJ.not_isArc _ _), ⟨l, trivial, rfl⟩]

end HoledDisc

end BarNatan
