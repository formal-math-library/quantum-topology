import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Canon.HigherCat.SegalFunctor

/-!
# The functor of cuts and the cuts of a simplex

The functor from the opposite of the simplex category to `Assoc^⊗` is defined by thresholds.  Its
value at `{0, …, n}` is the pointed set of the cuts of `{0, …, n}`, and a monotone map acts on it by
preimages of cuts.

See more: Lurie, *Higher Algebra*, Construction 4.1.2.9.

## Main results

* `SimplexCategory.Cut.bijective_ofFinPointed`: `⟨n⟩` is the set of cuts of `{0, …, n}`.
* `SSet.exists_cutNerve_eq`: a monotone map acts by preimages of cuts.
-/

universe u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace SimplexCategory.Cut

variable {m n : ℕ}

theorem rel_ofThreshold {t : ℕ} {x y : Fin (n + 1)} :
    (ofThreshold n t).rel x y ↔ (x.val < t ↔ y.val < t) :=
  Setoid.ker_def.trans decide_eq_decide

/-- **The cuts of `{0, …, n}`**: the base point of `⟨n⟩` gives the relation with one class, and each
other point a cut with two classes; every cut arises once. -/
theorem bijective_ofFinPointed (n : ℕ) : Function.Bijective (ofFinPointed (n := n)) := by
  have key : ∀ (i : Option (Fin n)) (x : Fin (n + 1)), (ofFinPointed i).rel 0 x ↔
      ∀ k ∈ i, x.val ≤ k.val := fun i x => by
    cases i with
    | none => exact (rel_ofThreshold (t := 0)).trans (by simp)
    | some k => exact (rel_ofThreshold (t := k.val + 1)).trans (by simp)
  refine ⟨fun i j h => Option.ext fun k => ?_, fun c => ?_⟩
  · have h' : ∀ x : Fin (n + 1), (∀ k ∈ i, x.val ≤ k.val) ↔ ∀ k ∈ j, x.val ≤ k.val := fun x => by
      rw [← key, ← key, h]
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some l => simpa using (h' (Fin.last n)).1 (by simp) l rfl |>.trans_lt l.isLt
    | some k' =>
      cases j with
      | none => simpa using (h' (Fin.last n)).2 (by simp) k' rfl |>.trans_lt k'.isLt
      | some l =>
        have h₁ := (h' k'.castSucc).1 (by simp) l rfl
        have h₂ := (h' l.castSucc).2 (by simp) k' rfl
        rw [Fin.ext (a := k') (b := l) (le_antisymm h₁ h₂)]
  · by_cases h : ∀ x, c.rel 0 x
    · exact ⟨none, Cut.ext <| Setoid.ext fun x y => (rel_ofThreshold (t := 0)).trans
        ⟨fun _ => c.rel.trans (c.rel.symm (h x)) (h y), fun _ => by simp⟩⟩
    · obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min {x | ¬ c.rel 0 x} (not_forall.1 h)
      have hx₀ : x ≠ 0 := by
        rintro rfl
        exact hx (c.rel.refl 0)
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hx₀
      have hk : ∀ a : Fin (n + 1), a.val < k.val + 1 ↔ c.rel 0 a := fun a =>
        ⟨fun ha => not_not.1 fun h' => hmin a h' ha, fun ha => not_le.1 fun h' =>
          hx (c.convex 0 k.succ a (Fin.zero_le _) h' ha)⟩
      refine ⟨some k, Cut.ext <| Setoid.ext fun a b => (rel_ofThreshold (t := k.val + 1)).trans ?_⟩
      rw [hk, hk]
      refine ⟨fun h' => ?_, fun h' => ⟨fun ha => c.rel.trans ha h', fun hb =>
        c.rel.trans hb (c.rel.symm h')⟩⟩
      by_cases ha : c.rel 0 a
      · exact c.rel.trans (c.rel.symm ha) (h'.1 ha)
      · exact ((c.atMostTwo a 0 b).resolve_left fun e => ha (c.rel.symm e)).resolve_left
          fun e => ha (h'.2 e)

/-- The preimage of a cut under a monotone map. -/
theorem comap_ofThreshold (α : Fin (m + 1) →o Fin (n + 1)) {t : ℕ} (ht : t ≤ n) :
    (ofThreshold n t).comap α = ofThreshold m (cutThreshold α t) :=
  Cut.ext <| Setoid.ext fun x y => by
    have h := HigherCat.lt_iff_val_lt_card α ⟨t, Nat.lt_succ_of_le ht⟩
    simp only [Fin.lt_def] at h
    exact (rel_ofThreshold (t := t)).trans ((iff_congr (h x) (h y)).trans
      (rel_ofThreshold (t := cutThreshold α t)).symm)

/-- The functor of cuts takes a cut to its preimage. -/
theorem ofFinPointed_cutFunctor {a b : SimplexCategory} (α : a ⟶ b) (i : Option (Fin b.len)) :
    ofFinPointed ((Ass.Hom.toFinPointed (cutFunctor.map α.op)).hom.toFun i) =
      (ofFinPointed i).comap α.toOrderHom := by
  have h₀ {m : ℕ} {t : ℕ} (ht : t = 0 ∨ m < t) : ofThreshold m t = ofFinPointed none :=
    Cut.ext <| Setoid.ext fun x y => (rel_ofThreshold (t := t)).trans <|
      Iff.trans (by omega) (rel_ofThreshold (t := 0)).symm
  cases i with
  | none =>
    refine (h₀ (.inl ?_)).symm.trans (comap_ofThreshold α.toOrderHom (Nat.zero_le _)).symm
    simp [cutThreshold]
  | some k =>
    refine Eq.trans ?_ (comap_ofThreshold α.toOrderHom k.isLt).symm
    change ofFinPointed (cutMap α.toOrderHom k) = _
    unfold cutMap
    split_ifs with h
    · exact congrArg (ofThreshold _) (Nat.sub_add_cancel h.1)
    · exact (h₀ (t := cutThreshold α.toOrderHom (k.val + 1)) (by omega)).symm

end SimplexCategory.Cut

namespace SSet

/-- **The functor of cuts.**  On the opposite categories a monotone map from `{0, …, m}` to
`{0, …, n}` gives the map from the cuts of `{0, …, n}` to those of `{0, …, m}` that takes a cut to
its preimage, with the order of `{1, …, n}` on each fibre. -/
theorem exists_cutNerve_eq {a b : SimplexCategory} (α : a ⟶ b) :
    ∃ g : Ass.Hom b.len a.len,
      cutNerve.{u}.app (op ⦋1⦌) (.up (ComposableArrows.mk₁ α.op)) = assEdge g ∧
      (∀ i, Cut.ofFinPointed (g.toFinPointed.hom.toFun i) =
        (Cut.ofFinPointed i).comap α.toOrderHom) ∧ ∀ j, (g.fibre j).Pairwise (· < ·) := by
  refine ⟨cutFunctor.map α.op, ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_),
    Cut.ofFinPointed_cutFunctor α, fun _ => (List.sortedLT_finRange _).pairwise.filter _⟩
  erw [Category.comp_id, Category.id_comp]
  rfl

end SSet
