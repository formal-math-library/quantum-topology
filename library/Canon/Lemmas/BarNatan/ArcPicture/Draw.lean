/-
Drawing the strings of a planar pairing one after another.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Flows
import Canon.Lemmas.BarNatan.ArcPicture.Strung

/-!
# Drawing strings

Marked points on the circles of a disc with holes are paired by an involution.  If every flow modulo
two through the pairs is the difference of a function on the faces, then the pairs are joined by
disjoint strings.  First strings are drawn that join different circles, as long as there are circles
to be joined; they leave one region.  Then each further string has its ends on one face.

## Main results

* `BarNatan.HoledDisc.IsTurn.exists_isStrung`
-/

open Set Metric Topology Filter Jordan Equiv

noncomputable section

namespace BarNatan.HoledDisc

variable {ι : Type} {H : HoledDisc ι} {D : Type*} {v : D → Option ι} {φ : D → ℝ} {σ α β : Perm D}

/-- A larger set of strings. -/
theorem card_support_lt [Fintype D] [DecidableEq D] {a b : D} (hab : a ≠ b) (ha : β a = a)
    (hb : β b = b) : β.support.card < (β * swap a b).support.card := by
  refine Finset.card_lt_card ⟨fun d hd => ?_, fun h => ?_⟩
  · rw [Perm.mem_support] at hd ⊢
    have h1 : d ≠ a := fun h => hd (h ▸ ha)
    have h2 : d ≠ b := fun h => hd (h ▸ hb)
    rwa [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  · have h1 : a ∈ (β * swap a b).support := by
      rw [Perm.mem_support, Perm.mul_apply, swap_apply_left, hb]
      exact hab.symm
    exact Perm.mem_support.1 (h h1) ha

/-- One more string of the involution `α`. -/
theorem mul_swap_apply [DecidableEq D] (hα : ∀ d, α (α d) = d) (hβα : ∀ d, β d = d ∨ β d = α d)
    {a : D} (ha : β a = a) (hb : β (α a) = α a) (d : D) :
    (β * swap a (α a)) d = d ∨ (β * swap a (α a)) d = α d := by
  by_cases h1 : d = a
  · exact Or.inr (by rw [h1, Perm.mul_apply, swap_apply_left, hb])
  by_cases h2 : d = α a
  · exact Or.inr (by rw [h2, Perm.mul_apply, swap_apply_right, ha, hα])
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  exact hβα d

/-- **A planar pairing is drawn.**  If every flow through the pairs of marked points is the
difference of a function on the faces, then the pairs are joined by disjoint strings. -/
theorem IsTurn.exists_isStrung [Finite ι] [DecidableEq ι] [Fintype D] (hσ : H.IsTurn v φ σ)
    (hα : ∀ d, α (α d) = d)
    (hpot : ∀ z, IsFlow v α z → ∃ F : D → ZMod 2, (∀ d, F (σ (α d)) = F d) ∧
      ∀ d, F d + F (α d) = z d) : ∃ A, H.IsStrung v φ α A := by
  classical
  have hfix : ∀ β : Perm D, (∀ d, β d = d ∨ β d = α d) → ∀ a, β a ≠ α a →
      β a = a ∧ β (α a) = α a ∧ a ≠ α a := by
    intro β hβα a h
    have ha := (hβα a).resolve_right h
    have hne : a ≠ α a := fun h' => h (ha.trans h')
    refine ⟨ha, (hβα (α a)).resolve_right fun h' => ?_, hne⟩
    rw [hα] at h'
    exact hne (β.injective (h'.trans ha.symm)).symm
  -- strings that leave one region
  obtain ⟨β, ⟨hβα, A, hA, hconn⟩, hmax⟩ := (Set.toFinite {β : Perm D | (∀ d, β d = d ∨ β d = α d) ∧
      ∃ A, H.IsStrung v φ β A ∧ IsPreconnected (H.inner \ ⋃ d, A d)}).exists_maximalFor
    (fun β => β.support.card) _ ⟨1, fun _ => Or.inl rfl, fun _ => ∅,
      ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun d hd => absurd rfl hd, by simp, by simp⟩,
      by simpa using H.isPreconnected_inner⟩
  have hjoin : ∀ a, Relation.EqvGen (fun c c' => ∃ d, v d = c ∧ v (β d) = c') (v a) (v (α a)) := by
    intro a
    by_contra h
    obtain ⟨ha, hb, hab⟩ := hfix β hβα a fun h' => h (.rel _ _ ⟨a, rfl, congrArg v h'⟩)
    have hclose : ∀ d, β d = d → H.along (v d) (φ d) ∈ closure (H.inner \ ⋃ d, A d) := by
      intro d hd
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨p, hp, hpi⟩ := mem_closure_iff_nhds.1
        (H.surface_subset_closure_inner (H.along_mem_surface (v d) (φ d))) _
        (inter_mem hV (hA.isClosed.isOpen_compl.mem_nhds (hA.notMem hσ hd)))
      exact ⟨p, hp.1, hpi, hp.2⟩
    obtain ⟨L, hL, hLS⟩ := H.exists_isArc_of_isPreconnected hA.isClosed
      (R := H.inner \ (⋃ d, A d) ∪ {H.along (v a) (φ a), H.along (v (α a)) (φ (α a))})
      (hconn.subset_closure subset_union_left (union_subset subset_closure
        (pair_subset (hclose a ha) (hclose _ hb))))
      (union_subset (sdiff_le_sdiff_right H.inner_subset_surface)
        (pair_subset ⟨H.along_mem_surface _ _, hA.notMem hσ ha⟩
          ⟨H.along_mem_surface _ _, hA.notMem hσ hb⟩))
      (H.along_mem_range _ _) (H.along_mem_range _ _) (fun h => hab (hσ.injective h))
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    exact (card_support_lt hab ha hb).not_ge (hmax
      ⟨mul_swap_apply hα hβα ha hb, _, hA.insert hσ hab ha hb hL hLS,
        hA.isPreconnected_insert ha hb hL hLS
          (P := Relation.EqvGen (fun c c' => ∃ d, v d = c ∧ v (β d) = c') (v a))
          (fun d => ⟨fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ ⟨d, rfl, rfl⟩)),
            fun h => h.trans _ _ _ (.rel _ _ ⟨d, rfl, rfl⟩)⟩) (.refl _) h hconn⟩
      (card_support_lt hab ha hb).le)
  -- further strings
  obtain ⟨β', ⟨hβα', ⟨A', hA'⟩, hjoin'⟩, hmax'⟩ := (Set.toFinite {β : Perm D |
      (∀ d, β d = d ∨ β d = α d) ∧ (∃ A, H.IsStrung v φ β A) ∧ ∀ a, Relation.EqvGen
        (fun c c' => ∃ d, v d = c ∧ v (β d) = c') (v a) (v (α a))}).exists_maximalFor
    (fun β => β.support.card) _ ⟨β, hβα, ⟨A, hA⟩, hjoin⟩
  have h : β' = α := by
    ext a
    by_contra h
    obtain ⟨ha, hb, hab⟩ := hfix β' hβα' a h
    obtain ⟨L, hL, hLS⟩ := hA'.exists_isArc hσ hab ha hb
      (sameCycle_of_eqvGen hα hpot hA'.involutive hβα' ha hab.symm (hjoin' a))
    refine (card_support_lt hab ha hb).not_ge (hmax' ⟨mul_swap_apply hα hβα' ha hb,
      ⟨_, hA'.insert hσ hab ha hb hL hLS⟩, fun d => ?_⟩ (card_support_lt hab ha hb).le)
    have h3 := hjoin' d
    generalize v d = c at h3 ⊢
    generalize v (α d) = c' at h3 ⊢
    induction h3 with
    | rel c c' h =>
      obtain ⟨e, rfl, rfl⟩ := h
      by_cases h1 : e = a
      · rw [h1, ha]
        exact .refl _
      by_cases h2 : e = α a
      · rw [h2, hb]
        exact .refl _
      exact .rel _ _ ⟨e, rfl, by rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]⟩
    | refl c => exact .refl _
    | symm c c' _ ih => exact .symm _ _ ih
    | trans c c' c'' _ _ ih ih' => exact .trans _ _ _ ih ih'
  exact ⟨A', h ▸ hA'⟩

end BarNatan.HoledDisc
