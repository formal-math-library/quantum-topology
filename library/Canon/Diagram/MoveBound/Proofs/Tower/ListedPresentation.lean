/-
A bounded presentation of the group of a listed complex.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Presented
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Bounded presentations of listed complexes

The loops of a connected listed complex with labels up to `n` are presented by `(n + 1)²`
generators and relators of length at most `n + 3`, each generator is a walk of at most `2 n + 3`
labels, and a closed walk of `k` labels is a word of length at most `k`.

## Main results

* `LowDimensionalTopology.Tower.exists_treeTest_short`: a certificate of short walks.
* `LowDimensionalTopology.Tower.exists_bounded_presentation`: the presentation.
* `LowDimensionalTopology.Tower.exists_bounded_presentation_of_homeomorph`: the same for a space
  homeomorphic to the complex, as a polyhedron is by `exists_listedComplex`.
-/

open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (GenWord relatorSet walkVal)
open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : ℕ × List (List ℕ)} {a b v : ℕ}

/-- A walk contains one from each of its labels to its end. -/
theorem exists_walk_suffix {l : List ℕ} (h : isWalk c a b l) (hv : v ∈ l) :
    ∃ l', isWalk c v b l' ∧ l'.Sublist l := by
  induction h using walk_induction with
  | base hb =>
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨[v], hb, List.Sublist.refl _⟩
  | step a x r ha hax hr ih =>
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact ⟨_, ha, List.Sublist.refl _⟩
    · obtain ⟨l', h', hs⟩ := ih hv'
      exact ⟨l', h', hs.cons _⟩

/-- A walk can be made free of repetitions. -/
theorem exists_walk_nodup {l : List ℕ} (h : isWalk c a b l) :
    ∃ l', isWalk c a b l' ∧ l'.Nodup := by
  induction h using walk_induction with
  | base hb => exact ⟨[b], hb, List.nodup_singleton b⟩
  | step a x r ha hax hr ih =>
    obtain ⟨l', h', hd⟩ := ih
    by_cases hmem : a ∈ l'
    · obtain ⟨l'', h'', hs⟩ := exists_walk_suffix h' hmem
      exact ⟨l'', h'', hs.nodup hd⟩
    · match l', h', hd, hmem with
      | [], h', _, _ => simp [isWalk] at h'
      | e :: t, h', hd, hmem =>
        obtain rfl : e = x := by
          simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq, List.head?_cons,
            Option.some.injEq] at h'
          exact h'.1.1.1
        exact ⟨a :: e :: t, isWalk_cons_cons.2 ⟨rfl, hax, h'⟩, List.nodup_cons.2 ⟨hmem, hd⟩⟩

/-- Two labels joined by a walk are joined by one of at most `n + 1` labels. -/
theorem exists_walk_short {l : List ℕ} (h : isWalk c a b l) :
    ∃ l', isWalk c a b l' ∧ l'.length ≤ c.1 + 1 := by
  obtain ⟨l', h', hd⟩ := exists_walk_nodup h
  refine ⟨l', h', (hd.subperm fun x hx => List.mem_range.2 ?_).length_le.trans_eq List.length_range⟩
  exact Nat.lt_succ_of_le (le_of_isWalk h' x hx)

/-- **A certificate of short walks.** -/
theorem exists_treeTest_short [PathConnectedSpace (tetrahedraSpace c)] (ha : SameMember c a a) :
    ∃ P, treeTest c a P = true ∧ ∀ v, SameMember c v v → (P.getD v []).length ≤ c.1 + 1 := by
  classical
  have hw : ∀ v, SameMember c v v → ∃ l, isWalk c a v l ∧ l.length ≤ c.1 + 1 := fun v hv =>
    let ⟨_, hl⟩ := (joined_iff_exists_walk ha hv).1 (PathConnectedSpace.joined _ _)
    exists_walk_short hl
  let walk : ℕ → List ℕ := fun v =>
    if v = a then [a] else if h : SameMember c v v then (hw v h).choose else []
  refine ⟨(List.range (c.1 + 1)).map walk, treeTest_iff.2 ?_, fun v hv => ?_⟩
  all_goals
    have hget : ∀ v, v ≤ c.1 → ((List.range (c.1 + 1)).map walk).getD v [] = walk v := by
      intro v hv
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  · refine ⟨(hget a ha.1).trans (if_pos rfl), ha, fun v hv => ?_⟩
    rw [hget v hv.1]
    by_cases hva : v = a
    · subst hva
      simp [walk, ha]
    · simp only [walk, if_neg hva, dif_pos hv]
      exact (hw v hv).choose_spec.1
  · rw [hget v hv.1]
    by_cases hva : v = a
    · simp [walk, hva]
    · simp only [walk, if_neg hva, dif_pos hv]
      exact (hw v hv).choose_spec.2

/-- A word whose letters go to words of length at most one goes to one no longer. -/
theorem norm_lift_mk_le {α β : Type*} [DecidableEq β] (f : α → FreeGroup β)
    (hf : ∀ a, (f a).norm ≤ 1) (w : List (α × Bool)) :
    (FreeGroup.lift f (FreeGroup.mk w)).norm ≤ w.length := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p t ih =>
    rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul, List.length_cons]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    have : (FreeGroup.lift f (FreeGroup.mk [p])).norm ≤ 1 := by
      obtain ⟨k, _ | _⟩ := p <;> simp [FreeGroup.lift_mk, FreeGroup.norm_inv_eq, hf k]
    omega

/-- **Bounded presentation.**  The loops at a label of a connected listed complex have
`(n + 1)²` generators and relators of length at most `n + 3`, and the loop of a closed walk is a
word no longer than the walk and each generator has the value of a short walk. -/
theorem exists_bounded_presentation [PathConnectedSpace (tetrahedraSpace c)]
    (ha : SameMember c a a) :
    ∃ φ : FreeGroup (Fin (pairBound c)) →*
        FundamentalGroup (tetrahedraSpace c) (labelVertex ha),
      Function.Surjective φ ∧
      (∃ R : Set (FreeGroup (Fin (pairBound c))), φ.ker = Subgroup.normalClosure R ∧
        ∀ r ∈ R, r.toWord.length ≤ c.1 + 3) ∧
      (∀ l, isWalk c a a l → ∀ γ : Path (labelVertex ha) (labelVertex ha),
        (labelTransport c).toFun γ = walkVal (stepVal c) l →
        ∃ w, w.toWord.length ≤ l.length ∧
          φ w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∧
      ∀ k, ∃ l, isWalk c a a l ∧ l.length ≤ 2 * (c.1 + 1) + 1 ∧
        loopValue ha (φ (FreeGroup.of k)) = walkVal (stepVal c) l := by
  classical
  obtain ⟨P, h, hP⟩ := exists_treeTest_short ha
  set Q := listPresentation c P
  let ψ : FreeGroup (Fin (pairBound c)) →* listedGroup Q :=
    (PresentedGroup.mk _).comp (FreeGroup.map Fin.val)
  let s : FreeGroup ℕ →* FreeGroup (Fin (pairBound c)) :=
    FreeGroup.lift fun k => if hk : k < pairBound c then FreeGroup.of ⟨k, hk⟩ else 1
  have hs1 : ∀ k, (if hk : k < pairBound c then FreeGroup.of (⟨k, hk⟩ : Fin (pairBound c))
      else 1).norm ≤ 1 := fun k => by
    split_ifs <;> simp [FreeGroup.norm_of, FreeGroup.norm_one]
  have hψs : ψ.comp s = PresentedGroup.mk (relations Q) := FreeGroup.ext_hom _ _ fun k => by
    by_cases hk : k < pairBound c
    · simp [ψ, s, hk]
    · simpa [ψ, s, hk] using (PresentedGroup.one_of_mem (rels := relations Q)
        (x := FreeGroup.of k) (Or.inr ⟨k, not_lt.1 hk, rfl⟩)).symm
  have hsψ : s.comp (FreeGroup.map Fin.val) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by simp [s]
  refine ⟨(loopEquiv h ha).symm.toMonoidHom.comp ψ, fun g => ?_,
    ⟨s '' relatorSet Q.2, ?_, ?_⟩, fun l hl γ hγ => ?_, fun k => ?_⟩
  · obtain ⟨y, hy⟩ := PresentedGroup.mk_surjective _ (loopEquiv h ha g)
    refine ⟨s y, ?_⟩
    simp [show ψ (s y) = loopEquiv h ha g from (DFunLike.congr_fun hψs y).trans hy]
  · rw [show ((loopEquiv h ha).symm.toMonoidHom.comp ψ).ker = ψ.ker from
      MonoidHom.ker_mulEquiv_comp ψ (loopEquiv h ha).symm]
    refine le_antisymm (fun y hy => ?_) (Subgroup.normalClosure_le_normal ?_)
    · have hle : Subgroup.normalClosure (relations Q) ≤
          (Subgroup.normalClosure (s '' relatorSet Q.2)).comap s := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro r (hr | ⟨k, hk, rfl⟩)
        · exact Subgroup.subset_normalClosure (Set.mem_image_of_mem s hr)
        · simp [s, show ¬ k < pairBound c from not_lt.2 hk]
      have := hle (PresentedGroup.mk_eq_one_iff.1 (MonoidHom.mem_ker.1 hy))
      rwa [Subgroup.mem_comap, ← MonoidHom.comp_apply, hsψ] at this
    · rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hψs]
      exact PresentedGroup.one_of_mem (Or.inl hr)
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    refine (norm_lift_mk_le _ hs1 w).trans ?_
    rcases List.mem_append.1 hw with hw' | hw'
    · rcases List.mem_append.1 hw' with hw'' | hw''
      · obtain ⟨m, -, x, -, y, -, z, -, -, rfl⟩ := mem_faceWords.1 hw''
        simp [faceWord]
      · obtain ⟨k, -, -, rfl⟩ := mem_pairWords.1 hw''
        simp
    · obtain ⟨v, hv, rfl⟩ := mem_treeWords.1 hw'
      simp only [walkWord, List.length_map, List.length_zip, List.length_tail]
      have := hP v hv
      omega
  · refine ⟨(s (FreeGroup.mk (walkWord l)))⁻¹, ?_, ?_⟩
    · change FreeGroup.norm _ ≤ _
      rw [FreeGroup.norm_inv_eq]
      refine (norm_lift_mk_le _ hs1 _).trans ?_
      simp [walkWord]
    · rw [map_inv, MonoidHom.comp_apply, show ψ (s (FreeGroup.mk (walkWord l))) =
        listedVal Q (walkWord l) from DFunLike.congr_fun hψs _, ← map_inv, ← loopEquiv_mk h hγ]
      exact (loopEquiv h ha).symm_apply_apply _
  · obtain ⟨-, -, hwalk⟩ := treeTest_iff.1 h
    set x := ((loopEquiv h ha).symm.toMonoidHom.comp ψ) (FreeGroup.of k)
    have hx : loopValue ha x = treeVal c (treePath c P) Set.univ k := by
      obtain ⟨l, hl, hlv⟩ := mem_range_loopValue.1 ⟨x, rfl⟩
      have he : toListed c P (loopValue ha x) = toListed c P (PresentedGroup.of k.1) := by
        rw [← loopEquiv_apply h ha, toListed_of]
        simp [x, ψ, listedVal]
        rfl
      have := congrArg (fromListed h) he
      rw [fromListed_toListed, fromListed_toListed, closeHom_of, ← hlv,
        closeHom_walkVal h hl, hlv] at this
      exact this
    by_cases hk : SameMember c k.1.unpair.1 k.1.unpair.2
    · obtain ⟨h1, v1⟩ := isWalk_concat (hwalk _ hk.left) hk
      obtain ⟨h2, v2⟩ := isWalk_reverse (hwalk _ hk.right)
      obtain ⟨h3, v3⟩ := isWalk_append h1 h2
      refine ⟨_, h3, ?_, hx.trans ?_⟩
      · have := hP _ hk.left
        have := hP _ hk.right
        simp only [List.length_append, List.length_tail, List.length_reverse, List.length_cons,
          List.length_nil]
        omega
      · rw [v3, v1, v2, treeVal, if_pos ⟨hk, trivial⟩, stepVal, Nat.pair_unpair]
        rfl
    · refine ⟨[a], isWalk_singleton.2 ⟨rfl, rfl, ha⟩, by simp, hx.trans ?_⟩
      rw [treeVal, if_neg fun hh => hk hh.1]
      rfl

/-- **Bounded presentation of a polyhedron.**  The presentation transported to a space
homeomorphic to the complex: a closed walk of `k` labels at the base gives a word of length at most
`k` for the image of its loop. -/
theorem exists_bounded_presentation_of_homeomorph {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (e : tetrahedraSpace c ≃ₜ X) (ha : SameMember c a a) :
    ∃ φ : FreeGroup (Fin (pairBound c)) →* FundamentalGroup X (e (labelVertex ha)),
      Function.Surjective φ ∧
      (∃ R : Set (FreeGroup (Fin (pairBound c))), φ.ker = Subgroup.normalClosure R ∧
        ∀ r ∈ R, r.toWord.length ≤ c.1 + 3) ∧
      ∀ l, isWalk c a a l → ∀ γ : Path (labelVertex ha) (labelVertex ha),
        (labelTransport c).toFun γ = walkVal (stepVal c) l →
        ∃ w, w.toWord.length ≤ l.length ∧
          φ w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map e.continuous)) := by
  have : PathConnectedSpace (tetrahedraSpace c) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨φ, hφ, ⟨R, hR, hlen⟩, hw, -⟩ := exists_bounded_presentation ha
  have hb := FundamentalGroup.map_homeomorph_bijective e (labelVertex ha)
  refine ⟨(FundamentalGroup.map (e : C(tetrahedraSpace c, X)) _).comp φ, hb.2.comp hφ,
    ⟨R, by rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 hb.1, MonoidHom.comap_bot, hR],
      hlen⟩, fun l hl γ hγ => ?_⟩
  obtain ⟨w, hwl, hwφ⟩ := hw l hl γ hγ
  exact ⟨w, hwl, by rw [MonoidHom.comp_apply, hwφ]; rfl⟩

end LowDimensionalTopology.Tower
