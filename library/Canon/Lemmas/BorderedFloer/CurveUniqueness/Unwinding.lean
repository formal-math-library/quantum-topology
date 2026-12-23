/-
Replacing components that run several times round a curve.
-/
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Parallel
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding

/-!
# Collections without components that are proper powers

Every type D structure of a collection of decorated curves is the type D structure of a collection
without components that are proper powers: a component that runs several times round a curve becomes that curve
with the wound local system.

## Main statements

* `BorderedFloer.CurveUniqueness.exists_isTypeDOfCurves_primitive`: such a collection exists.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

/-- A primitive word gives curves that are no proper powers, in every parametrisation. -/
theorem not_isProperPower_of_isPrimitiveWord {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) {l : ℕ}
    {v : Fin (l + 1) → ZMod 4} (hv : IsPrimitiveWord v) (c : DecoratedCurve)
    (h : IsFreelyHomotopic (fun t => H.symm (c.curve t)) (wordCurve v)) : ¬ c.IsProperPower := by
  rintro ⟨δ, n, hn, hδ, hcδ⟩
  have hclosed : IsClosedCurve fun t => H.symm (δ t) :=
    (isClosedCurve_of_isFreelyHomotopic
      (isFreelyHomotopic_torusChange (isTorusChange_symm hH) (isFreelyHomotopic_refl hδ.1))).1
  obtain ⟨σ, hσ⟩ := exists_isSheet_of_isClosedCurve hclosed
  have h' : IsFreelyHomotopic (wordCurve v) fun t => H.symm (δ (n * t)) :=
    isFreelyHomotopic_trans (isFreelyHomotopic_symm h) (isFreelyHomotopic_torusChange (isTorusChange_symm hH) hcδ)
  exact hv _ n hn ((holonomy_eq_of_isFreelyHomotopic h').trans (holonomy_comp_mul hσ hclosed n))

/-- The type D structure of a collection is that of a collection without components that are
proper powers. -/
theorem exists_isTypeDOfCurves_primitive {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    {r : ℕ} {C : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : IsTypeDOfCurves N C H) :
    ∃ C' : Fin r → DecoratedCurve,
      (∀ c, ¬ (C' c).IsProperPower) ∧ IsTypeDOfCurves N C' H := by
  obtain ⟨hH, k, w, N', hw, hidem, hδ, heq⟩ := h
  choose l v s hv hprim hhom using fun c => exists_root (hw c).1
  choose δ hδ' hγδ using fun c => exists_isImmersedCurve_isFreelyHomotopic
    (isClosedCurve_of_isFreelyHomotopic (isFreelyHomotopic_torusChange hH
      (isFreelyHomotopic_refl (isClosedCurve_wordCurve (v c))))).1
  let C' : Fin r → DecoratedCurve := fun c =>
    ⟨δ c, (s c + 1) * (C c).rank, windMatrix (s c) (C c).monodromy,
      Nat.mul_pos (Nat.succ_pos _) (C c).rank_pos, hδ' c⟩
  have hC' : ∀ c, IsFreelyHomotopic (fun t => H.symm ((C' c).curve t)) (wordCurve (v c)) := fun c =>
    isFreelyHomotopic_symm (by simpa using isFreelyHomotopic_torusChange (isTorusChange_symm hH) (hγδ c))
  choose pos hletter hpos using fun c =>
    exists_pos_of_parallel (hw c).1 (isReducedWord_repeatWord (hv c) (s c)) true (hhom c)
  -- the words rotated onto repetitions
  let F : WordFold w (fun c => (C c).monodromy) (fun c => repeatWord (v c) (s c))
      (fun c => (C c).monodromy) :=
    { image := id
      dir := fun _ => true
      pos := pos
      letter := hletter
      pos_add_one := hpos
      mark := fun c => (pos c).symm (Fin.last _)
      pos_mark := fun c => (pos c).apply_symm_apply _
      sum := fun b =>
        { toFun := fun x => x ⟨b, rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun u c i => u (Fin.cast (congrArg (fun d => (C d).rank) c.2) i)
          left_inv := fun x => funext fun ⟨c, hc⟩ => by cases hc; rfl
          right_inv := fun _ => rfl }
      sum_single := by rintro b ⟨c, rfl⟩ u; simp }
  refine ⟨C', fun c => not_isProperPower_of_isPrimitiveWord hH (hprim c) _ (hC' c), hH, l, v,
    wordTypeD v hv fun c => (C' c).monodromy, fun c => ⟨hv c, hC' c⟩, fun _ => rfl, rfl, ?_⟩
  exact CurveExistence.isHomotopyEquivalent_trans heq (CurveExistence.isHomotopyEquivalent_trans
    (F.isHomotopyEquivalent (fun c => (hw c).1) (fun c => isReducedWord_repeatWord (hv c) _) N'
      hidem hδ (wordTypeD _ (fun c => isReducedWord_repeatWord (hv c) _) fun c => (C c).monodromy)
      (fun _ => rfl) rfl)
    (isHomotopyEquivalent_repeatWord s v hv fun c => (C c).monodromy))

end BorderedFloer.CurveUniqueness
