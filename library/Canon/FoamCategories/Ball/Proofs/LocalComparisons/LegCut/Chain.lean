/-
Chain maps between diagrams whose crossings keep their numbers.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComponentHomotopy

/-!
# Maps of diagrams with numbered crossings

If two uncoloured diagrams have as many crossings, of equal signs at equal numbers, maps between
the resolutions of equal choices that keep the degrees and commute with the steps form a chain
map, with no signs.

## Main definitions

* `FloerLinks.InnerMoves.SameChoices`: equal choices.

## Main results

* `FloerLinks.InnerMoves.exists_numberedMap`: the chain map.
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat

namespace FloerLinks.InnerMoves

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram}

/-- The choices are equal at crossings of equal numbers. -/
def SameChoices (r : D.State) (r' : D'.State) : Prop :=
  ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' → (r c : ℕ) = r' c'

set_option maxHeartbeats 500000 in
-- the state spaces of resolutions make the transitions slow to unify
/-- **Maps between equal choices form a chain map.** -/
theorem exists_numberedMap (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hn : D'.numCrossings = D.numCrossings)
    (hpos : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' →
      (D'.IsPositive c' ↔ D.IsPositive c))
    (φ : ∀ (r : D.State) (r' : D'.State), SameChoices r r' →
      (StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')))
    (hstep : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' →
      ∀ r t r' t' er et (h : D.IsStepAt c r t) (h' : D'.IsStepAt c' r' t'),
        (StateSpace.foamMap N ℤ (D'.stepFoam h')).comp (φ r r' er) =
          (φ t t' et).comp (StateSpace.foamMap N ℤ (D.stepFoam h)))
    (hpart : ∀ r r' er j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ r r' er x ∈ StateSpace.part N ℤ (D'.resolution r') j) :
    ∃ F : GradedChainMap N D D' 0,
      (∀ r r', ¬SameChoices r r' → F.component r r' = 0) ∧
      ∀ r r' er, F.component r r' = φ r r' er := by
  classical
  set ι := finCongr hn.symm
  have hι : ∀ c, ((ι c : Fin D'.numCrossings) : ℕ) = c := fun _ => rfl
  have hone : ∀ {E : DrawnDiagram}, E.IsUncoloured → ∀ c : Fin E.numCrossings,
      min (E.leftColour c) (E.rightColour c) + 1 = 2 := fun hE c => by
    simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, show ∀ e, _ = 1 from hE]
  obtain ⟨next, hnext⟩ : ∃ next : D.State → D'.State,
      ∀ r c, (next r (ι c) : ℕ) = r c :=
    ⟨fun r c' => ⟨r (ι.symm c'), by
      have := (r (ι.symm c')).2
      have := hone hD (ι.symm c')
      have := hone hD' c'
      omega⟩, fun r c => congrArg (fun d => (r d : ℕ)) (ι.symm_apply_apply c)⟩
  have heq : ∀ r, SameChoices r (next r) := fun r c c' e => by
    rw [show c' = ι c from Fin.ext e.symm, hnext]
  have huniq : ∀ {r : D.State} {r' : D'.State}, SameChoices r r' →
      next r = r' := fun {r r'} h => funext fun c' => by
    obtain ⟨c, rfl⟩ := ι.surjective c'
    exact Fin.ext ((hnext r c).trans (h c (ι c) (hι c).symm))
  have hsurj : Function.Surjective next := fun r' => by
    refine ⟨fun c => ⟨r' (ι c), by
      have := (r' (ι c)).2
      have := hone hD c
      have := hone hD' (ι c)
      omega⟩, ?_⟩
    refine huniq (r' := r') ?_
    intro c c' e
    exact congrArg (fun d => (r' d : ℕ)) (show ι c = c' from Fin.ext e)
  have hinj : Function.Injective next := fun r t h => funext fun c =>
    Fin.ext ((hnext r c).symm.trans ((congrArg (fun s => (s (ι c) : ℕ)) h).trans (hnext t c)))
  have hsign : ∀ c, D'.crossingSign (ι c) = D.crossingSign c := fun c => by
    unfold DrawnDiagram.crossingSign
    simp only [hpos c (ι c) (hι c).symm]
  have hdeg : ∀ r, D'.stateDegree (next r) = D.stateDegree r := fun r => by
    unfold DrawnDiagram.stateDegree
    rw [← ι.sum_comp]
    simp only [hsign, hnext]
  have hshift : ∀ r, D'.stateShift N (next r) = D.stateShift N r := fun r => by
    unfold DrawnDiagram.stateShift
    rw [← ι.sum_comp]
    simp only [hsign, hnext, DrawnDiagram.baseShift, DrawnDiagram.leftColour,
      DrawnDiagram.rightColour, show ∀ e, D.colour e = 1 from hD,
      show ∀ e, D'.colour e = 1 from hD']
  have hiff : ∀ c r t,
      D'.IsStepAt (ι c) (next r) (next t) ↔ D.IsStepAt c r t := fun c r t => by
    unfold DrawnDiagram.IsStepAt
    rw [ι.surjective.forall]
    simp only [Fin.ext_iff, hnext, hι, ne_eq, hpos c (ι c) (hι c).symm]
  have hstepSign : ∀ c r, D'.stepSign (ι c) (next r) = D.stepSign c r := fun c r => by
    unfold DrawnDiagram.stepSign
    rw [Finset.sum_filter, ← ι.sum_comp, ← Finset.sum_filter]
    simp only [hnext, Fin.lt_def, hι]
  obtain ⟨f, f_next, f_zero, f_eq⟩ :
      ∃ f : ∀ r r', StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution r'), (∀ r, f r (next r) = φ r (next r) (heq r)) ∧
      (∀ r r', next r ≠ r' → f r r' = 0) ∧ ∀ r r' er, f r r' = φ r r' er :=
    ⟨fun r r' => if e : SameChoices r r' then φ r r' e else 0, fun r => dif_pos (heq r),
      fun r r' h => dif_neg fun e => h (huniq e), fun r r' er => dif_pos er⟩
  have support : ∀ r r', f r r' ≠ 0 →
      D'.stateDegree r' = D.stateDegree r := fun r r' hne => by
    obtain rfl : next r = r' := by_contra fun e => hne (f_zero r r' e)
    exact hdeg r
  have comm : ∀ r t x, D'.transition N ℤ (next r) (next t) (φ r (next r) (heq r) x) =
      φ t (next t) (heq t) (D.transition N ℤ r t x) := fun r t x => by
    simp only [DrawnDiagram.transition, LinearMap.sum_apply, map_sum]
    rw [← ι.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases u : D.IsStepAt c r t
    · have h := LinearMap.congr_fun
        (hstep c (ι c) (hι c).symm r t _ _ (heq r) (heq t) u ((hiff c r t).2 u)) x
      simp only [LinearMap.comp_apply] at h
      rw [dif_pos u, dif_pos ((hiff c r t).2 u), hstepSign, LinearMap.smul_apply,
        LinearMap.smul_apply, h, map_zsmul]
    · rw [dif_neg u, dif_neg (mt (hiff c r t).1 u), LinearMap.zero_apply, LinearMap.zero_apply,
        map_zero]
  have f_comm : ∀ r r'', D'.stateDegree r'' = D.stateDegree r + 1 → ∀ x,
      ∑ r', D'.transition N ℤ r' r'' (f r r' x) =
        ∑ r', f r' r'' (D.transition N ℤ r r' x) := by
    intro r r'' _ x
    obtain ⟨t, rfl⟩ := hsurj r''
    have e₁ : ∑ r', D'.transition N ℤ r' (next t) (f r r' x) =
        D'.transition N ℤ (next r) (next t) (f r (next r) x) :=
      Finset.sum_eq_single (next r)
        (fun b _ hb => by rw [f_zero r b (Ne.symm hb), LinearMap.zero_apply, map_zero])
        fun h => absurd (Finset.mem_univ _) h
    have e₂ : ∑ r', f r' (next t) (D.transition N ℤ r r' x) =
        f t (next t) (D.transition N ℤ r t x) :=
      Finset.sum_eq_single t
        (fun b _ hb => by rw [f_zero b _ (hinj.ne hb), LinearMap.zero_apply])
        fun h => absurd (Finset.mem_univ _) h
    rw [e₁, e₂, f_next, f_next]
    exact comm r t x
  let F : GradedChainMap N D D' 0 :=
    { toFun := fun i => componentMap f i i
      comm := fun i i' => by
        by_cases hi : i' = i + 1
        · subst hi
          exact LinearMap.ext fun x =>
            (componentMap_differential f support f_comm i _ rfl x).symm
        · rw [D'.differential_eq_zero N ℤ hi, D.differential_eq_zero N ℤ hi,
            LinearMap.zero_comp, LinearMap.comp_zero]
      shifts := fun i j x hx => by
        rw [add_zero]
        refine componentMap_mem_chainPart f (fun r r' n y hy => ?_) i i j hx
        by_cases h : next r = r'
        · subst h
          rw [f_next, hshift, add_sub_cancel_right]
          exact hpart r _ _ n y hy
        · rw [f_zero r r' h, LinearMap.zero_apply]
          exact zero_mem _ }
  have hF : ∀ r r', F.component r r' = f r r' := fun r r' => by
    unfold GradedChainMap.component
    split_ifs with hd
    · refine LinearMap.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
      show componentMap f _ _ _ _ = _
      rw [componentMap_apply,
        Finset.sum_eq_single (⟨r, rfl⟩ : {s : D.State // D.stateDegree s = D.stateDegree r})
          (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
    · by_contra hne
      exact hd (support r r' (Ne.symm hne))
  exact ⟨F, fun r r' h => (hF r r').trans (f_zero r r' fun e => h (e ▸ heq r)),
    fun r r' er => (hF r r').trans (f_eq r r' er)⟩

end FloerLinks.InnerMoves

end
