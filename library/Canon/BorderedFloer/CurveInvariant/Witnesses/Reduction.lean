/-
Reduction of collections of pulled tight curves.
-/
import Canon.Lemmas.FurtherNotions.BorderedCurves.EquivalentCollections

/-!
# Collections of pulled tight curves can be reduced

A pulled tight curve whose class is a proper power is unwound, and parallel pulled tight curves are
joined.  So every collection of pulled tight curves is equivalent to a reduced one.

## Main results

* `Supplements.CurveReduction.exists_isReducedCollection`: the reduced collection.
* `Supplements.CurveReduction.isEquivalent_map`: collections that are equivalent component by
  component are equivalent.
-/

namespace Supplements.CurveReduction

open BorderedFloer BorderedFloer.PuncturedTorus BorderedFloer.CurvePosition
  BorderedFloer.CurveUniqueness FurtherNotions.BorderedCurves

/-- Equivalent collections stay equivalent when one component is added to both. -/
theorem isEquivalent_cons (a : DecoratedCurve) {S T : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent S T) : DecoratedCurve.IsEquivalent (a ::ₘ S) (a ::ₘ T) := by
  induction h with
  | rel S T h =>
    obtain ⟨U, ⟨c, c', h, rfl, rfl⟩ | ⟨c₁, c₂, c, h, rfl, rfl⟩⟩ := h
    · exact .rel _ _ ⟨a ::ₘ U, Or.inl ⟨c, c', h, Multiset.cons_swap .., Multiset.cons_swap ..⟩⟩
    · exact .rel _ _ ⟨a ::ₘ U, Or.inr ⟨c₁, c₂, c, h, by
        rw [Multiset.cons_swap, Multiset.cons_swap a c₂], Multiset.cons_swap ..⟩⟩
  | refl S => exact .refl _
  | symm S T _ ih => exact ih.symm
  | trans S T V _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- An equivalence of single curves is one of collections that contain them. -/
theorem isEquivalent_cons_of_single {c d : DecoratedCurve} (h : DecoratedCurve.IsEquivalent {c} {d})
    (U : Multiset DecoratedCurve) : DecoratedCurve.IsEquivalent (c ::ₘ U) (d ::ₘ U) := by
  induction U using Multiset.induction with
  | empty => exact h
  | cons a U ih =>
    rw [Multiset.cons_swap c, Multiset.cons_swap d]
    exact isEquivalent_cons a ih

/-- Collections that are equivalent component by component are equivalent. -/
theorem isEquivalent_map {ι : Type*} {f g : ι → DecoratedCurve}
    (h : ∀ i, DecoratedCurve.IsEquivalent {f i} {g i}) (s : Multiset ι) :
    DecoratedCurve.IsEquivalent (s.map f) (s.map g) := by
  induction s using Multiset.induction with
  | empty => exact .refl _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.map_cons]
    exact .trans _ _ _ (isEquivalent_cons_of_single (h i) _) (isEquivalent_cons _ ih)

/-- A pulled tight curve is equivalent to one whose free homotopy class is no proper power. -/
theorem exists_not_isProperPower {c : DecoratedCurve} (ht : c.IsPulledTight) :
    ∃ d : DecoratedCurve, d.IsPulledTight ∧ ¬ d.IsProperPower ∧
      ∀ U, DecoratedCurve.IsEquivalent (c ::ₘ U) (d ::ₘ U) := by
  obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy c.curve)
  induction h : W.norm using Nat.strong_induction_on generalizing c W with
  | _ N ih =>
    by_cases hp : c.IsProperPower
    swap
    · exact ⟨c, ht, hp, fun U => .refl _⟩
    obtain ⟨δ₀, n, hn, hδ₀, hc⟩ := hp
    obtain ⟨δ, hδ, hδ₀δ, hmin⟩ := CurveUniqueness.exists_isPulledTight hδ₀
    have hcδ : IsFreelyHomotopic c.curve fun t => δ (n * t) :=
      isFreelyHomotopic_trans hc (isFreelyHomotopic_comp_mul hδ₀δ n)
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    let d : DecoratedCurve := ⟨δ, (s + 1) * c.rank, windMatrix s c.monodromy,
      Nat.mul_pos s.succ_pos c.rank_pos, hδ⟩
    have hd : d.IsPulledTight := ⟨fun x hx =>
      ht.1 x (isFreelyHomotopic_trans hcδ (isFreelyHomotopic_comp_mul hx _)), hmin⟩
    have hr : IsRegularlyHomotopic c.curve fun t => δ ((s + 1 : ℕ) * t) :=
      isRegularlyHomotopic_of_hasTightTurning c.isImmersed
        (isImmersedCurve_comp_mul hδ s.succ_ne_zero) (hasTightTurning_of_isPulledTight ht)
        ((hasTightTurning_comp_mul_iff hδ s.succ_pos).2 (hasTightTurning_of_isPulledTight hd)) hcδ
    have hu : c.IsUnwinding d := by
      refine ⟨s + 1, LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) finProdFinEquiv.symm, hn, hr,
        fun v => funext fun x => ?_⟩
      obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective x
      simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply,
        Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv finProdFinEquiv _ _ fun z => ?_
      rw [Equiv.symm_apply_apply]
      exact congrArg (· * v z) (windMatrix_apply s c.monodromy y z).symm
    -- the class of the root is shorter
    obtain ⟨V, hV⟩ := ConjClasses.exists_rep (holonomy δ)
    obtain ⟨L, q, hL, hp⟩ := exists_lift hδ.1 hV.symm
    have e : ConjClasses.mk (V ^ (s + 1)) = ConjClasses.mk W := by
      rw [show ConjClasses.mk W = holonomy c.curve from hW,
        holonomy_eq_of_isFreelyHomotopic hcδ]
      exact (holonomy_eq_of_lift (isImmersedCurve_comp_mul hδ s.succ_ne_zero).1
        (hL.comp_mul (s + 1)) fun t => hp _).symm
    obtain ⟨g, hg⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
    rw [← conj_pow] at hg
    have hV' : ConjClasses.mk (g * V * g⁻¹) = holonomy d.curve := by
      rw [← show ConjClasses.mk V = holonomy δ from hV]
      exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, rfl⟩).symm
    obtain ⟨d', hd', hnp, hdd'⟩ := ih _ (by
      rw [← h, ← hg]
      exact norm_lt_norm_pow (ne_one_of_isPulledTight hd hV'.symm) hn) hd _ hV' rfl
    exact ⟨d', hd', hnp, fun U => .trans _ _ _ (.rel _ _ ⟨U, Or.inl ⟨c, d, Or.inr hu, rfl, rfl⟩⟩)
      (hdd' U)⟩

/-- Two pulled tight curves that are parallel are equivalent to one on the curve of the second. -/
theorem exists_join {d c : DecoratedCurve} (hd : d.IsPulledTight) (hc : c.IsPulledTight)
    (h : IsParallel d.curve c.curve) : ∃ j : DecoratedCurve, j.curve = c.curve ∧
      ∀ U, DecoratedCurve.IsEquivalent (d ::ₘ c ::ₘ U) (j ::ₘ U) := by
  -- run the first curve in the direction of the second
  obtain ⟨d', hd', hr, hdd'⟩ : ∃ d' : DecoratedCurve, d'.IsPulledTight ∧
      IsFreelyHomotopic d'.curve c.curve ∧
        ∀ U, DecoratedCurve.IsEquivalent (d ::ₘ U) (d' ::ₘ U) := by
    rcases h with h | h
    · exact ⟨d, hd, h, fun U => .refl _⟩
    let d' : DecoratedCurve := ⟨fun t => d.curve (-t), d.rank, d.monodromy⁻¹, d.rank_pos,
      isImmersedCurve_reverse d.isImmersed⟩
    refine ⟨d', isPulledTight_reverse hd rfl, ?_, fun U => .rel _ _ ⟨U, Or.inl ⟨d, d',
      Or.inl ⟨LinearEquiv.refl _ _, Or.inr ⟨?_, fun v => ?_⟩⟩, rfl, rfl⟩⟩⟩
    · simpa [d'] using isFreelyHomotopic_reverse h
    · simpa [d'] using isRegularlyHomotopic_of_isPulledTight hd hd
        (isFreelyHomotopic_refl d.isImmersed.1)
    · simp [d']
  -- the direct sum of the local systems
  let e := (Module.finBasis (ZMod 2) ((Fin d'.rank → ZMod 2) × (Fin c.rank → ZMod 2))).equivFun
  obtain ⟨M, hM⟩ := exists_matrix_of_linearEquiv
    (e.symm.trans (((mulVecEquiv d'.monodromy).prodCongr (mulVecEquiv c.monodromy)).trans e))
  have : Nonempty (Fin c.rank) := ⟨⟨0, c.rank_pos⟩⟩
  let j : DecoratedCurve := ⟨c.curve, _, M, Module.finrank_pos, c.isImmersed⟩
  refine ⟨j, rfl, fun U => .trans _ _ _ (hdd' _) (.rel _ _ ⟨U, Or.inr ⟨d', c, j,
    ⟨isRegularlyHomotopic_of_isPulledTight hd' hc hr,
      isRegularlyHomotopic_of_isPulledTight hc hc (isFreelyHomotopic_refl c.isImmersed.1), e,
      fun u v => ?_⟩, rfl, rfl⟩⟩)⟩
  rw [(hM (e (u, v))).1]
  simp [mulVecEquiv]

/-- **Any collection of pulled tight curves can be reduced**: it is equivalent to a reduced
collection of pulled tight curves. -/
theorem exists_isReducedCollection (S : Multiset DecoratedCurve) (hS : ∀ c ∈ S, c.IsPulledTight) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsReducedCollection C ∧ (∀ c, (C c).IsPulledTight) ∧
      DecoratedCurve.IsEquivalent S (Finset.univ.val.map C) := by
  induction S using Multiset.induction with
  | empty => exact ⟨0, Fin.elim0, ⟨fun a => a.elim0, fun a => a.elim0⟩, fun a => a.elim0, .refl _⟩
  | cons c S ih =>
    obtain ⟨r, C, hC, ht, he⟩ := ih fun d hd => hS d (Multiset.mem_cons_of_mem hd)
    obtain ⟨d, hd, hdp, hcd⟩ := exists_not_isProperPower (hS c (Multiset.mem_cons_self ..))
    have h1 : DecoratedCurve.IsEquivalent (c ::ₘ S) (d ::ₘ Finset.univ.val.map C) :=
      .trans _ _ _ (hcd S) (isEquivalent_cons d he)
    by_cases hpar : ∃ a, IsParallel d.curve (C a).curve
    · obtain ⟨a, ha⟩ := hpar
      obtain ⟨j, hj, hjU⟩ := exists_join hd (ht a) ha
      have hcur : ∀ b, (Function.update C a j b).curve = (C b).curve := fun b => by
        rcases eq_or_ne b a with rfl | hb
        · rw [Function.update_self, hj]
        · rw [Function.update_of_ne hb]
      refine ⟨r, Function.update C a j, ?_, fun b => ?_, .trans _ _ _ h1 ?_⟩
      · simpa only [IsReducedCollection, DecoratedCurve.IsPeriodic, hcur] using hC
      · simpa only [DecoratedCurve.IsPulledTight, hcur] using ht b
      · have e1 : Finset.univ.val.map C = C a ::ₘ (Finset.univ.erase a).val.map C := by
          rw [← Multiset.map_cons C, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ a)]
        have e2 : Finset.univ.val.map (Function.update C a j) =
            j ::ₘ (Finset.univ.erase a).val.map C := by
          rw [← Finset.insert_erase (Finset.mem_univ a), Finset.insert_val_of_notMem
            (Finset.notMem_erase a _), Multiset.map_cons, Function.update_self, Finset.insert_erase
            (Finset.mem_univ a)]
          exact congrArg _ (Multiset.map_congr rfl fun b hb =>
            Function.update_of_ne (Finset.ne_of_mem_erase (s := .univ) hb) _ _)
        rw [e1, e2]
        exact hjU _
    · have hnp : ∀ b, ¬ IsParallel (C b).curve d.curve := fun b h => hpar ⟨b, h.symm⟩
      refine ⟨r + 1, Fin.cons d C, ⟨Fin.forall_fin_succ.2 ⟨fun h => hdp
        (isProperPower_of_isPeriodic h), hC.1⟩, ?_⟩, Fin.forall_fin_succ.2 ⟨hd, ht⟩, ?_⟩
      · intro x y hxy
        have hf := @isFreelyHomotopic_of_isRegularlyHomotopic
        cases x using Fin.cases with
        | zero =>
          cases y using Fin.cases with
          | zero => exact absurd rfl hxy
          | succ y => exact ⟨fun h => hpar ⟨y, Or.inl (hf h)⟩, fun h => hpar ⟨y, Or.inr (hf h)⟩⟩
        | succ x =>
          cases y using Fin.cases with
          | zero => exact ⟨fun h => hnp x (Or.inl (hf h)), fun h => hnp x (Or.inr (hf h))⟩
          | succ y => exact hC.2 fun h => hxy (congrArg Fin.succ h)
      · have e3 : Finset.univ.val.map (Fin.cons d C : Fin (r + 1) → DecoratedCurve) =
            d ::ₘ Finset.univ.val.map C := by
          simp [Fin.univ_succ]
        rw [e3]
        exact h1

end Supplements.CurveReduction
