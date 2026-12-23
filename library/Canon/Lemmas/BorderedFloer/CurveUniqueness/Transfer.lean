/-
Collections of curves with one type D structure in two parametrisations.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Collection
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Invariant

/-!
# Matching collections across parametrisations

Two collections of curves, each carried back by its change of parametrisation, match when their
curves are freely homotopic in pairs, possibly reversed, with conjugate local systems, inverted
then.  Matching is exactly having the same type D structures, when no curve is a proper power and
no two are parallel.

## Main results

* `BorderedFloer.CurveUniqueness.exists_equiv_of_isTypeDOfCurves₂`: one structure gives a matching.
* `BorderedFloer.CurveUniqueness.isTypeDOfCurves_of_equiv`: a matching gives the same structures.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

variable {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {H H' : ℝ × ℝ ≃ₜ ℝ × ℝ} {r r' : ℕ}
  {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}

/-- **Two collections with one type D structure match.** -/
theorem exists_equiv_of_isTypeDOfCurves₂ (hper : ∀ c, ¬ (C c).IsProperPower)
    (hne : Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve)
    (hper' : ∀ c, ¬ (C' c).IsProperPower)
    (hne' : Pairwise fun a b => ¬ IsParallel (C' a).curve (C' b).curve)
    (h : IsTypeDOfCurves N C H) (h' : IsTypeDOfCurves N C' H') :
    ∃ σ : Fin r ≃ Fin r', ∀ c,
      ∃ Λ : (Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2] (Fin (C' (σ c)).rank → ZMod 2),
        (IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
            (fun t => H'.symm ((C' (σ c)).curve t)) ∧ ∀ v,
            Λ ((C c).monodromy.val.mulVec v) = (C' (σ c)).monodromy.val.mulVec (Λ v)) ∨
          (IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
            (fun t => H'.symm ((C' (σ c)).curve (-t))) ∧ ∀ v,
            Λ ((C c).monodromy.val.mulVec v) =
              ((C' (σ c)).monodromy⁻¹).val.mulVec (Λ v)) := by
  obtain ⟨hH, k, w, N₁, hw, hidem, hδ, heq⟩ := h
  obtain ⟨hH', k', w', N₂, hw', hidem', hδ', heq'⟩ := h'
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isHomotopyEquivalent w (fun c => (C c).monodromy) N₁
    w' (fun c => (hw' c).1) (fun c => (C' c).monodromy) N₂ hidem' hδ'
    (isSimpleFamily_of_collection hH hper hne hw)
    (isSimpleFamily_of_collection hH' hper' hne' hw')
    (fun c => (C c).rank_pos) (fun c => (C' c).rank_pos) hidem hδ (fun c => (hw c).1)
    (CurveExistence.isHomotopyEquivalent_trans (CurveExistence.isHomotopyEquivalent_symm heq) heq')
  refine ⟨σ, fun c => ?_⟩
  obtain ⟨hk, i, Λ, ⟨hword, hconj⟩ | ⟨hword, hconj⟩⟩ := hσ c <;> refine ⟨Λ, ?_⟩
  · exact Or.inl ⟨isFreelyHomotopic_trans (hw c).2
      (isFreelyHomotopic_trans (isFreelyHomotopic_of_iterate_eq hk.symm hword)
        (isFreelyHomotopic_symm (hw' _).2)), hconj⟩
  · exact Or.inr ⟨isFreelyHomotopic_trans (hw c).2
      (isFreelyHomotopic_trans (isFreelyHomotopic_of_iterate_eq_sub hk.symm hword)
        (isFreelyHomotopic_reverse (isFreelyHomotopic_symm (hw' _).2))), hconj⟩

/-- **Matching collections have the same type D structures.** -/
theorem isTypeDOfCurves_of_equiv (h : IsTypeDOfCurves N C H) (hH' : IsTorusChange H')
    (σ : Fin r ≃ Fin r')
    (hσ : ∀ c, ∃ Λ : (Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2] (Fin (C' (σ c)).rank → ZMod 2),
      (IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
          (fun t => H'.symm ((C' (σ c)).curve t)) ∧ ∀ v,
          Λ ((C c).monodromy.val.mulVec v) = (C' (σ c)).monodromy.val.mulVec (Λ v)) ∨
        (IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
          (fun t => H'.symm ((C' (σ c)).curve (-t))) ∧ ∀ v,
          Λ ((C c).monodromy.val.mulVec v) =
            ((C' (σ c)).monodromy⁻¹).val.mulVec (Λ v))) :
    IsTypeDOfCurves N C' H' := by
  classical
  obtain ⟨-, k, w, N₁, hw, hidem, hδ, heq⟩ := h
  choose Λ hΛ using hσ
  let d : Fin r → Bool := fun c => decide
    (IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
        (fun t => H'.symm ((C' (σ c)).curve t)) ∧ ∀ v,
      Λ c ((C c).monodromy.val.mulVec v) = (C' (σ c)).monodromy.val.mulVec (Λ c v))
  have hd : ∀ c, if d c then IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
        (fun t => H'.symm ((C' (σ c)).curve t)) ∧ ∀ v,
        Λ c ((C c).monodromy.val.mulVec v) = (C' (σ c)).monodromy.val.mulVec (Λ c v)
      else IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
        (fun t => H'.symm ((C' (σ c)).curve (-t))) ∧ ∀ v,
        Λ c ((C c).monodromy.val.mulVec v) =
          ((C' (σ c)).monodromy⁻¹).val.mulVec (Λ c v) := fun c => by
    by_cases hc : d c
    · rw [if_pos hc]
      exact of_decide_eq_true hc
    · rw [if_neg hc]
      exact (hΛ c).resolve_left fun h => hc (decide_eq_true h)
  have hword : ∀ b, ∃ u : Fin (k (σ.symm b) + 1) → ZMod 4, IsReducedWord u ∧
      IsFreelyHomotopic (fun t => H'.symm ((C' b).curve t)) (wordCurve u) := fun b => by
    obtain ⟨c, rfl⟩ := σ.surjective b
    rw [σ.symm_apply_apply]
    have h := hd c
    by_cases hc : d c
    · rw [if_pos hc] at h
      exact ⟨w c, (hw c).1, isFreelyHomotopic_trans (isFreelyHomotopic_symm h.1) (hw c).2⟩
    · rw [if_neg hc] at h
      refine ⟨fun i => w c (Fin.rev i) + 2, isReducedWord_rev (hw c).1, isFreelyHomotopic_trans ?_
        (isFreelyHomotopic_wordCurve_reverse (w c))⟩
      simpa using isFreelyHomotopic_reverse
        (isFreelyHomotopic_trans (isFreelyHomotopic_symm h.1) (hw c).2)
  choose u hu using hword
  have hwords : ∀ c, if d c then IsFreelyHomotopic (wordCurve (w c)) (wordCurve (u (σ c)))
      else IsFreelyHomotopic (wordCurve (w c)) fun t => wordCurve (u (σ c)) (-t) := fun c => by
    have h := hd c
    by_cases hc : d c <;> simp only [hc, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
      refine isFreelyHomotopic_trans (isFreelyHomotopic_symm (hw c).2)
        (isFreelyHomotopic_trans h.1 ?_)
    · exact (hu (σ c)).2
    · exact isFreelyHomotopic_reverse (hu (σ c)).2
  choose pos hletter hpos using fun c =>
    exists_pos_of_parallel (hw c).1 (hu (σ c)).1 (d c) (hwords c)
  have hsum : ∀ b, ∃ e : ((c : {c // σ c = b}) → Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (C' b).rank → ZMod 2), ∀ (c : {c // σ c = b}) v,
      e (Pi.single c ((C c).monodromy.val.mulVec v)) =
        if d c.1 then (C' b).monodromy.val.mulVec (e (Pi.single c v))
          else ((C' b).monodromy⁻¹).val.mulVec (e (Pi.single c v)) := fun b => by
    obtain ⟨c₀, rfl⟩ := σ.surjective b
    have key : ∀ c : {c // σ c = σ c₀}, c = ⟨c₀, rfl⟩ := fun c => Subtype.ext (σ.injective c.2)
    refine ⟨{
      toFun := fun f => Λ c₀ (f ⟨c₀, rfl⟩)
      map_add' := fun f g => map_add (Λ c₀) _ _
      map_smul' := fun a f => map_smul (Λ c₀) _ _
      invFun := fun v c => (key c).symm ▸ (Λ c₀).symm v
      left_inv := fun f => funext fun c => by
        obtain rfl := key c
        exact (Λ c₀).symm_apply_apply _
      right_inv := fun v => (Λ c₀).apply_symm_apply v }, fun c v => ?_⟩
    obtain rfl := key c
    have h := hd c₀
    by_cases hc : d c₀ <;> simp only [hc, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
      simpa using h.2 v
  choose e he using hsum
  let F : WordFold w (fun c => (C c).monodromy) u (fun b => (C' b).monodromy) :=
    { image := σ
      dir := d
      pos := pos
      letter := hletter
      pos_add_one := hpos
      mark := fun c => (pos c).symm (if d c then Fin.last _ else 0)
      pos_mark := fun c => (pos c).apply_symm_apply _
      sum := e
      sum_single := he }
  refine ⟨hH', fun b => k (σ.symm b), u,
    wordTypeD u (fun b => (hu b).1) fun b => (C' b).monodromy, hu, fun _ => rfl, rfl,
    CurveExistence.isHomotopyEquivalent_trans heq ?_⟩
  exact F.isHomotopyEquivalent (fun c => (hw c).1) (fun b => (hu b).1) N₁ hidem hδ _
    (fun _ => rfl) rfl

end BorderedFloer.CurveUniqueness
