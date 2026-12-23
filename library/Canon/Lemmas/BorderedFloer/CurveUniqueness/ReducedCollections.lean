/-
Reduced collections of decorated curves up to equivalence.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClasses
import Canon.Lemmas.BorderedFloer.CurvePosition.TotalTurning
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass

/-!
# Reduced collections of decorated curves

Equivalence of collections of decorated curves allows components on one curve to be joined and
components that run several times round another curve to be unwound.  A collection without
null-homotopic components is equivalent to a reduced one, and this is unique: reduced collections
are equivalent only if their components correspond, moved by regular homotopies, possibly reversed,
with isomorphic local systems.

## Main results

* `BorderedFloer.isEquivalent_iff_exists_equiv`: equivalence of reduced collections.
* `BorderedFloer.exists_isReducedCollection_isEquivalent`: the reduced form of a collection.
-/

noncomputable section

namespace BorderedFloer

open PuncturedTorus RegularHomotopy CurveUniqueness CurvePosition

namespace ReducedCollection

variable (x y : DecoratedCurve) {c c' : DecoratedCurve} {k : ℤ}

/-- The local system of `c` on the curve of `y` run round `k` times. -/
def onMultiple (c : DecoratedCurve) (hk : k ≠ 0) : DecoratedCurve :=
  ⟨fun t => y.curve (k * t), c.rank, c.monodromy, c.rank_pos,
    isImmersedCurve_comp_intCast_mul y.isImmersed hk⟩

open Classical in
/-- The decorated curve `c` with the curve of `y` in place of that of `x`, if it runs round `x`, and
nothing otherwise. -/
def exchange (c : DecoratedCurve) : Multiset DecoratedCurve :=
  if h : ∃ k : {k : ℤ // k ≠ 0}, IsRegularlyHomotopic c.curve fun t => x.curve (k * t) then
    {onMultiple y c h.choose.2} else 0

variable {x y}

/-- A decorated curve that runs round `x` is put on the curve of `y`. -/
theorem exchange_eq (hx : ¬ x.IsPeriodic) (hk : k ≠ 0)
    (h : IsRegularlyHomotopic c.curve fun t => x.curve (k * t)) :
    exchange x y c = {onMultiple y c hk} := by
  have h' : ∃ k : {k : ℤ // k ≠ 0}, IsRegularlyHomotopic c.curve fun t => x.curve (k * t) :=
    ⟨⟨k, hk⟩, h⟩
  have hi {k : ℤ} (hk : k ≠ 0) := isImmersedCurve_comp_intCast_mul x.isImmersed hk
  have e : (h'.choose : ℤ) = k := eq_of_isRegularlyHomotopic_mul hx h'.choose.2 hk
    (isRegularlyHomotopic_trans (hi h'.choose.2) c.isImmersed (hi hk)
      (isRegularlyHomotopic_symm c.isImmersed (hi h'.choose.2) h'.choose_spec) h)
  rw [exchange, dif_pos h']
  simp only [onMultiple, e]

/-- A decorated curve that does not run round `x` is left out. -/
theorem exchange_eq_zero
    (h : ∀ k : ℤ, k ≠ 0 → ¬ IsRegularlyHomotopic c.curve fun t => x.curve (k * t)) :
    exchange x y c = 0 :=
  dif_neg fun ⟨k, hk⟩ => h k k.2 hk

/-- The curves that run round `c` are exchanged as `c` is. -/
theorem exists_exchange_eq_or (hx : ¬ x.IsPeriodic) (c : DecoratedCurve) :
    (∃ (k : ℤ) (hk : k ≠ 0), exchange x y c = {onMultiple y c hk} ∧
        ∀ (c' : DecoratedCurve) (m : ℤ) (hm : m ≠ 0),
          (IsRegularlyHomotopic c'.curve fun t => c.curve (m * t)) →
            exchange x y c' = {onMultiple y c' (mul_ne_zero hk hm)}) ∨
      exchange x y c = 0 ∧ ∀ (c' : DecoratedCurve) (m : ℤ), m ≠ 0 →
        (IsRegularlyHomotopic c'.curve fun t => c.curve (m * t)) → exchange x y c' = 0 := by
  have hi {c : DecoratedCurve} {k : ℤ} (hk : k ≠ 0) :=
    isImmersedCurve_comp_intCast_mul c.isImmersed hk
  by_cases hc : ∃ k : ℤ, k ≠ 0 ∧ IsRegularlyHomotopic c.curve fun t => x.curve (k * t)
  · obtain ⟨k, hk, hc⟩ := hc
    refine Or.inl ⟨k, hk, exchange_eq hx hk hc, fun c' m hm h => exchange_eq hx _ ?_⟩
    refine isRegularlyHomotopic_trans c'.isImmersed (hi hm) (hi (mul_ne_zero hk hm)) h ?_
    convert isRegularlyHomotopic_comp_mul c.isImmersed (hi hk) hc hm using 3 with t
    push_cast
    ring
  · refine Or.inr ⟨exchange_eq_zero fun k hk h2 => hc ⟨k, hk, h2⟩, fun c' m hm h =>
      exchange_eq_zero fun l hl h2 => hc ?_⟩
    obtain ⟨n, rfl, hn⟩ := exists_eq_mul_of_not_isPeriodic hx c.isImmersed hm hl
      (isRegularlyHomotopic_trans (hi hm) c'.isImmersed (hi hl)
        (isRegularlyHomotopic_symm c'.isImmersed (hi hm) h) h2)
    exact ⟨n, right_ne_zero_of_mul hl, hn⟩

/-- **Exchanging a root** keeps equivalence of collections. -/
theorem isEquivalent_exchange (hx : ¬ x.IsPeriodic) {S T : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent S T) :
    DecoratedCurve.IsEquivalent (S.map (exchange x y)).sum (T.map (exchange x y)).sum := by
  have hy {k : ℤ} (hk : k ≠ 0) {f : ℝ → ℝ} (h : ∀ t, f t = k * t) :
      IsRegularlyHomotopic (fun t => y.curve (k * t)) fun t => y.curve (f t) :=
    isRegularlyHomotopic_of_eq (isImmersedCurve_comp_intCast_mul y.isImmersed hk) fun t => by
      rw [h]
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  | rel S T h =>
    obtain ⟨U, ⟨a, b, h, rfl, rfl⟩ | ⟨a, b, c, ⟨ha, hb, e, he⟩, rfl, rfl⟩⟩ := h
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      obtain ⟨k, hk, hb, hab⟩ | ⟨hb, hab⟩ := exists_exchange_eq_or (y := y) hx b
      · have hm : ∃ (m : ℤ) (hm : m ≠ 0), exchange x y a = {onMultiple y a (mul_ne_zero hk hm)} ∧
            ((onMultiple y a (mul_ne_zero hk hm)).IsIsomorphic (onMultiple y b hk) ∨
              (onMultiple y a (mul_ne_zero hk hm)).IsUnwinding (onMultiple y b hk)) := by
          rcases h with ⟨e, ⟨h, he⟩ | ⟨h, he⟩⟩ | ⟨m, e, hm, h, he⟩
          · exact ⟨1, one_ne_zero, hab a 1 one_ne_zero (by simpa using h),
              Or.inl ⟨e, Or.inl ⟨hy (by simpa using hk) fun t => by simp, he⟩⟩⟩
          · exact ⟨-1, by simp, hab a (-1) (by simp) (by simpa using h),
              Or.inl ⟨e, Or.inr ⟨hy (by simpa using hk) fun t => by simp, he⟩⟩⟩
          · have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            exact ⟨m, hm0, hab a m hm0 (by simpa using h),
              Or.inr ⟨m, e, hm, hy (mul_ne_zero hk hm0) fun t => by push_cast; ring, he⟩⟩
        obtain ⟨m, hm, ha, h⟩ := hm
        rw [ha, hb, Multiset.singleton_add, Multiset.singleton_add]
        exact .rel _ _ ⟨_, Or.inl ⟨_, _, h, rfl, rfl⟩⟩
      · obtain ⟨m, hm, h⟩ : ∃ m : ℤ, m ≠ 0 ∧
            IsRegularlyHomotopic a.curve fun t => b.curve (m * t) := by
          rcases h with ⟨e, ⟨h, he⟩ | ⟨h, he⟩⟩ | ⟨m, e, hm, h, he⟩
          · exact ⟨1, one_ne_zero, by simpa using h⟩
          · exact ⟨-1, by simp, by simpa using h⟩
          · exact ⟨m, by exact_mod_cast (by omega : m ≠ 0), by simpa using h⟩
        rw [hb, hab a m hm h]
        exact .refl _
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      obtain ⟨k, hk, hc, hac⟩ | ⟨hc, hac⟩ := exists_exchange_eq_or (y := y) hx c
      · rw [hc, hac a 1 one_ne_zero (by simpa using ha), hac b 1 one_ne_zero (by simpa using hb),
          Multiset.singleton_add, Multiset.singleton_add, Multiset.singleton_add]
        have h1 := hy (k := k * 1) (f := fun t => k * t) (by simpa using hk) fun t => by simp
        exact .rel _ _ ⟨_, Or.inr ⟨onMultiple y a (by simpa using hk),
          onMultiple y b (by simpa using hk), onMultiple y c hk, ⟨h1, h1, e, he⟩, rfl, rfl⟩⟩
      · rw [hc, hac a 1 one_ne_zero (by simpa using ha), hac b 1 one_ne_zero (by simpa using hb),
          zero_add]
        exact .refl _

/-- A curve that is no multiple of another one runs round a curve once, in either direction. -/
theorem eq_one_or_eq_neg_one (hc : ¬ c.IsPeriodic) (hk : k ≠ 0)
    (h : IsRegularlyHomotopic c.curve fun t => x.curve (k * t)) : k = 1 ∨ k = -1 := by
  by_contra! hk1
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact hc ⟨x.curve, n, by omega, x.isImmersed, by simpa using h⟩
  · exact hc ⟨fun t => x.curve (-t), n, by omega, isImmersedCurve_reverse x.isImmersed,
      by simpa using h⟩

variable {r r' : ℕ} {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}

/-- At most one component of a reduced collection runs round a given curve. -/
theorem eq_of_isRegularlyHomotopic (hC : IsReducedCollection C) {a b : Fin r} {k l : ℤ} (hk : k ≠ 0)
    (hl : l ≠ 0) (ha : IsRegularlyHomotopic (C a).curve fun t => x.curve (k * t))
    (hb : IsRegularlyHomotopic (C b).curve fun t => x.curve (l * t)) : a = b := by
  by_contra hab
  have hi {k : ℤ} (hk : k ≠ 0) := isImmersedCurve_comp_intCast_mul x.isImmersed hk
  have hb' := isRegularlyHomotopic_symm (C b).isImmersed (hi hl) hb
  obtain rfl | rfl : k = l ∨ k = -l := by
    have h1 := eq_one_or_eq_neg_one (hC.1 a) hk ha
    have h2 := eq_one_or_eq_neg_one (hC.1 b) hl hb
    omega
  · exact (hC.2 hab).1 (isRegularlyHomotopic_trans (C a).isImmersed (hi hk) (C b).isImmersed ha hb')
  · refine (hC.2 hab).2 (isRegularlyHomotopic_trans (C a).isImmersed (hi hk)
      (isImmersedCurve_reverse (C b).isImmersed) ha ?_)
    simpa using isRegularlyHomotopic_comp_mul (hi hl) (C b).isImmersed hb' (k := -1) (by simp)

/-- The collection in which a root of a component is exchanged. -/
theorem sum_exchange (hx : ¬ x.IsPeriodic) (hC : IsReducedCollection C) {a : Fin r} (hk : k ≠ 0)
    (ha : IsRegularlyHomotopic (C a).curve fun t => x.curve (k * t)) :
    ((Finset.univ.val.map C).map (exchange x y)).sum = {onMultiple y (C a) hk} := by
  rw [Multiset.map_map]
  change ∑ i, exchange x y (C i) = _
  rw [Finset.sum_eq_single a, exchange_eq hx hk ha]
  · exact fun b _ hb => exchange_eq_zero fun l hl h => hb (eq_of_isRegularlyHomotopic hC hl hk h ha)
  · exact fun h => absurd (Finset.mem_univ a) h

/-- A curve of a primitive class is no proper power. -/
theorem not_isProperPower {W : FreeGroup (Fin 2)} {m : ℤ} (hW : IsPrimitive W)
    (h : HasClass c.curve W m) : ¬ c.IsProperPower := by
  rw [isProperPower_iff]
  rintro ⟨g, n, hn, hg⟩
  rw [h.holonomy_eq, ConjClasses.mk_eq_mk_iff_isConj] at hg
  obtain ⟨a, ha⟩ := isConj_iff.1 hg.symm
  exact hW (a * g * a⁻¹) n hn (by rw [conj_pow, ha])

/-- **Components of equivalent reduced collections correspond.** -/
theorem exists_isIsomorphic (hC : IsReducedCollection C) (hC' : IsReducedCollection C')
    (h : DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C'))
    (a : Fin r) : ∃ b, (C a).IsIsomorphic (C' b) := by
  obtain ⟨W, -, hW, -⟩ := exists_isPrimitive_eq_pow 1
  obtain ⟨γ, hγ⟩ := exists_hasClass W 1
  let y : DecoratedCurve := ⟨γ, 1, 1, one_pos, hγ.isImmersed⟩
  have hy {k : ℤ} (hk : k ≠ 0) (c : DecoratedCurve) :
      HasClass (onMultiple y c hk).curve (W ^ k) (k * 1) := hγ.comp_mul hk
  have h1 := isEquivalent_exchange (x := C a) (y := y) (hC.1 a) h
  rw [sum_exchange (hC.1 a) hC (a := a) one_ne_zero
    (isRegularlyHomotopic_of_eq (C a).isImmersed fun t => by simp)] at h1
  by_cases hb : ∃ (b : Fin r') (k : ℤ), k ≠ 0 ∧
      IsRegularlyHomotopic (C' b).curve fun t => (C a).curve (k * t)
  · obtain ⟨b, k, hk, hb⟩ := hb
    rw [sum_exchange (hC.1 a) hC' hk hb] at h1
    have hWk : IsPrimitive (W ^ k) := by
      rcases eq_one_or_eq_neg_one (hC'.1 b) hk hb with rfl | rfl
      · simpa using hW
      · simpa using hW.inv
    obtain ⟨e, ⟨h2, he⟩ | ⟨h2, he⟩⟩ := exists_conj_of_isEquivalent
      (not_isProperPower (by simpa using hW) (hy _ _)) (not_isProperPower hWk (hy _ _)) h1
    · have h3 := holonomy_eq_of_isFreelyHomotopic h2
      rw [(hy _ _).holonomy_eq, (hy _ _).holonomy_eq, ConjClasses.mk_eq_mk_iff_isConj] at h3
      obtain rfl := eq_of_isConj_zpow hW one_ne_zero h3
      exact ⟨b, e, Or.inl ⟨isRegularlyHomotopic_symm (C' b).isImmersed (C a).isImmersed
        (by simpa using hb), he⟩⟩
    · have h3 := holonomy_eq_of_isFreelyHomotopic h2
      rw [(hy _ _).holonomy_eq, (hy hk _).comp_neg.holonomy_eq, ConjClasses.mk_eq_mk_iff_isConj,
        ← zpow_neg] at h3
      obtain rfl : k = -1 := by
        have := eq_of_isConj_zpow hW one_ne_zero h3
        omega
      exact ⟨b, e, Or.inr ⟨isRegularlyHomotopic_reverse_symm (C' b).isImmersed (C a).isImmersed
        (by simpa using hb), he⟩⟩
  · have h2 : ((Finset.univ.val.map C').map (exchange (C a) y)).sum = 0 := by
      rw [Multiset.map_map]
      exact Finset.sum_eq_zero fun b _ => exchange_eq_zero fun k hk h => hb ⟨b, k, hk, h⟩
    have h3 := CurvePosition.totalTurning_eq_of_isEquivalent h1
    rw [h2, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero,
      turns_eq (hy one_ne_zero (C a)).hasTurning] at h3
    exact absurd h3 (by simp [(C a).rank_pos.ne', onMultiple])

/-- Isomorphic components may be exchanged for one another. -/
theorem isEquivalent_map_add {ι : Type*} {f g : ι → DecoratedCurve}
    (h : ∀ i, (f i).IsIsomorphic (g i)) (s : Multiset ι) (U : Multiset DecoratedCurve) :
    DecoratedCurve.IsEquivalent (s.map f + U) (s.map g + U) := by
  induction s using Multiset.induction generalizing U with
  | empty => exact .refl _
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.cons_add]
    have h1 := ih (g i ::ₘ U)
    rw [Multiset.add_cons, Multiset.add_cons] at h1
    exact .trans _ _ _ (.rel _ _ ⟨_, Or.inl ⟨f i, g i, Or.inl (h i), rfl, rfl⟩⟩) h1

/-- A decorated curve that is not null-homotopic can be unwound until it is no multiple of another
one. -/
theorem exists_unwound (hc : ∀ x, ¬ IsFreelyHomotopic c.curve fun _ => x) :
    ∃ d : DecoratedCurve, ¬ d.IsPeriodic ∧
      ∀ U, DecoratedCurve.IsEquivalent (c ::ₘ U) (d ::ₘ U) := by
  by_cases hp : c.IsPeriodic
  swap
  · exact ⟨c, hp, fun U => .refl _⟩
  obtain ⟨δ, n, hn, hδ, h, hnp⟩ := exists_not_isPeriodic hc
  have hn2 : 2 ≤ n := by
    by_contra hn2
    obtain rfl : n = 1 := by omega
    obtain ⟨η, k, hk, hη, hcη⟩ := hp
    refine hnp ⟨δ, 1, 1, one_pos, hδ⟩ rfl ⟨η, k, hk, hη, ?_⟩
    exact isRegularlyHomotopic_trans hδ c.isImmersed (isImmersedCurve_comp_mul hη (by omega))
      (isRegularlyHomotopic_symm c.isImmersed hδ (by simpa using h)) hcη
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  let d : DecoratedCurve := ⟨δ, (s + 1) * c.rank, windMatrix s c.monodromy,
    Nat.mul_pos s.succ_pos c.rank_pos, hδ⟩
  refine ⟨d, hnp d rfl, fun U => .rel _ _ ⟨U, Or.inl ⟨c, d, Or.inr ⟨s + 1,
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) finProdFinEquiv.symm, hn2, h,
    fun v => funext fun x => ?_⟩, rfl, rfl⟩⟩⟩
  obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective x
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply,
    Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun z => ?_
  rw [Equiv.symm_apply_apply]
  exact congrArg (· * v z) (windMatrix_apply s c.monodromy y z).symm

/-- Two components on one curve, run round in either direction, can be joined. -/
theorem exists_join (h : IsRegularlyHomotopic c.curve c'.curve ∨
      IsRegularlyHomotopic c.curve fun t => c'.curve (-t)) :
    ∃ j : DecoratedCurve, j.curve = c'.curve ∧
      ∀ U, DecoratedCurve.IsEquivalent (c ::ₘ c' ::ₘ U) (j ::ₘ U) := by
  have hr (c : DecoratedCurve) : IsRegularlyHomotopic c.curve c.curve :=
    isRegularlyHomotopic_of_eq c.isImmersed fun _ => rfl
  -- run the first curve in the direction of the second
  obtain ⟨d, hd, hcd⟩ : ∃ d : DecoratedCurve, IsRegularlyHomotopic d.curve c'.curve ∧
      ∀ U, DecoratedCurve.IsEquivalent (c ::ₘ U) (d ::ₘ U) := by
    rcases h with h | h
    · exact ⟨c, h, fun U => .refl _⟩
    · let d : DecoratedCurve :=
        ⟨c'.curve, c.rank, c.monodromy⁻¹, c.rank_pos, c'.isImmersed⟩
      exact ⟨d, hr c', fun U => .rel _ _ ⟨U, Or.inl ⟨c, d, Or.inl ⟨LinearEquiv.refl _ _,
        Or.inr ⟨h, fun v => by simp [d]⟩⟩, rfl, rfl⟩⟩⟩
  -- the direct sum of the local systems
  let e := (Module.finBasis (ZMod 2) ((Fin d.rank → ZMod 2) × (Fin c'.rank → ZMod 2))).equivFun
  obtain ⟨M, hM⟩ := exists_matrix_of_linearEquiv
    (e.symm.trans (((mulVecEquiv d.monodromy).prodCongr (mulVecEquiv c'.monodromy)).trans e))
  have : Nonempty (Fin c'.rank) := ⟨⟨0, c'.rank_pos⟩⟩
  let j : DecoratedCurve := ⟨c'.curve, _, M, Module.finrank_pos, c'.isImmersed⟩
  refine ⟨j, rfl, fun U => .trans _ _ _ (hcd _) (.rel _ _ ⟨U, Or.inr ⟨d, c', j,
    ⟨hd, hr c', e, fun u v => ?_⟩, rfl, rfl⟩⟩)⟩
  rw [(hM (e (u, v))).1]
  simp [mulVecEquiv]

/-- A decorated curve that is not null-homotopic can be added to a reduced collection. -/
theorem exists_insert (hC : IsReducedCollection C)
    (hc : ∀ x, ¬ IsFreelyHomotopic c.curve fun _ => x) :
    ∃ (s : ℕ) (D : Fin s → DecoratedCurve), IsReducedCollection D ∧
      ∀ U, DecoratedCurve.IsEquivalent (c ::ₘ (Finset.univ.val.map C + U))
        (Finset.univ.val.map D + U) := by
  obtain ⟨d, hd, hcd⟩ := exists_unwound hc
  by_cases hpar : ∃ a, IsRegularlyHomotopic d.curve (C a).curve ∨
      IsRegularlyHomotopic d.curve fun t => (C a).curve (-t)
  · obtain ⟨a, ha⟩ := hpar
    obtain ⟨j, hj, hjU⟩ := exists_join ha
    have hcur (b) : (Function.update C a j b).curve = (C b).curve := by
      rcases eq_or_ne b a with rfl | hb
      · rw [Function.update_self, hj]
      · rw [Function.update_of_ne hb]
    refine ⟨r, Function.update C a j, ?_, fun U => .trans _ _ _ (hcd _) ?_⟩
    · simpa only [IsReducedCollection, DecoratedCurve.IsPeriodic, hcur] using hC
    · have e1 : Finset.univ.val.map C = C a ::ₘ (Finset.univ.erase a).val.map C := by
        rw [← Multiset.map_cons C, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ a)]
      have e2 : Finset.univ.val.map (Function.update C a j) =
          j ::ₘ (Finset.univ.erase a).val.map C := by
        rw [← Finset.insert_erase (Finset.mem_univ a), Finset.insert_val_of_notMem
          (Finset.notMem_erase a _), Multiset.map_cons, Function.update_self, Finset.insert_erase
          (Finset.mem_univ a)]
        exact congrArg _ (Multiset.map_congr rfl fun b hb =>
          Function.update_of_ne (Finset.ne_of_mem_erase (s := .univ) hb) _ _)
      rw [e1, e2, Multiset.cons_add, Multiset.cons_add]
      exact hjU _
  · refine ⟨r + 1, Fin.cons d C, ⟨Fin.forall_fin_succ.2 ⟨hd, hC.1⟩, fun i j hij => ?_⟩,
      fun U => .trans _ _ _ (hcd _) ?_⟩
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact ⟨fun h => hpar ⟨j, Or.inl h⟩, fun h => hpar ⟨j, Or.inr h⟩⟩
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          exact ⟨fun h => hpar ⟨i, Or.inl (isRegularlyHomotopic_symm (C i).isImmersed
            d.isImmersed h)⟩, fun h => hpar ⟨i, Or.inr (isRegularlyHomotopic_reverse_symm
              (C i).isImmersed d.isImmersed h)⟩⟩
        | succ j => exact hC.2 fun h => hij (congrArg Fin.succ h)
    · rw [show Finset.univ.val.map (Fin.cons d C : Fin (r + 1) → DecoratedCurve) =
        d ::ₘ Finset.univ.val.map C by simp [Fin.univ_succ], Multiset.cons_add]
      exact .refl _

/-- An isomorphic curve runs round the other one once, in either direction. -/
theorem exists_of_isIsomorphic (h : c.IsIsomorphic c') :
    ∃ k : ℤ, k ≠ 0 ∧ IsRegularlyHomotopic c.curve fun t => c'.curve (k * t) := by
  obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h
  · exact ⟨1, one_ne_zero, by simpa using h⟩
  · exact ⟨-1, by simp, by simpa using h⟩

/-- Isomorphisms match the components of reduced collections injectively. -/
theorem injective_of_isIsomorphic (hC : IsReducedCollection C) {f : Fin r → Fin r'}
    (hf : ∀ a, (C a).IsIsomorphic (C' (f a))) : Function.Injective f := fun a b hab => by
  obtain ⟨k, hk, ha⟩ := exists_of_isIsomorphic (hf a)
  obtain ⟨l, hl, hb⟩ := exists_of_isIsomorphic (hf b)
  rw [← hab] at hb
  exact eq_of_isRegularlyHomotopic hC hk hl ha hb

end ReducedCollection

open ReducedCollection

variable {r r' : ℕ} {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}

/-- **Equivalence of reduced collections.**  Two reduced collections of decorated curves are
equivalent exactly when their components correspond, with regularly homotopic curves, possibly
reversed, and isomorphic local systems. -/
theorem isEquivalent_iff_exists_equiv (hC : IsReducedCollection C) (hC' : IsReducedCollection C') :
    DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C') ↔
      ∃ e : Fin r ≃ Fin r', ∀ a, (C a).IsIsomorphic (C' (e a)) := by
  constructor
  · intro h
    choose f hf using exists_isIsomorphic hC hC' h
    choose g hg using exists_isIsomorphic hC' hC (.symm _ _ h)
    have hfi := injective_of_isIsomorphic hC hf
    have h1 := Fintype.card_le_of_injective f hfi
    have h2 := Fintype.card_le_of_injective g (injective_of_isIsomorphic hC' hg)
    exact ⟨.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hfi, h1.antisymm h2⟩), hf⟩
  · rintro ⟨e, he⟩
    have h1 := isEquivalent_map_add he Finset.univ.val 0
    rw [add_zero, add_zero] at h1
    convert h1 using 1
    rw [← Finset.univ_map_equiv_to_embedding e, Finset.map_val, Multiset.map_map]
    rfl

/-- **The reduced form of a collection.**  A finite collection of decorated curves, none of them
null-homotopic, is equivalent to a reduced one, and to no other up to the order of the components,
regular homotopy and reversal of their curves and isomorphism of their local systems. -/
theorem exists_isReducedCollection_isEquivalent (S : Multiset DecoratedCurve)
    (hS : ∀ c ∈ S, ∀ x, ¬ IsFreelyHomotopic c.curve fun _ => x) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsReducedCollection C ∧
      DecoratedCurve.IsEquivalent S (Finset.univ.val.map C) ∧
        ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve), IsReducedCollection C' →
          DecoratedCurve.IsEquivalent S (Finset.univ.val.map C') →
            ∃ e : Fin r ≃ Fin r', ∀ a, (C a).IsIsomorphic (C' (e a)) := by
  suffices h : ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsReducedCollection C ∧
      ∀ U, DecoratedCurve.IsEquivalent (S + U) (Finset.univ.val.map C + U) by
    obtain ⟨r, C, hC, h⟩ := h
    have h1 : DecoratedCurve.IsEquivalent S (Finset.univ.val.map C) := by simpa using h 0
    exact ⟨r, C, hC, h1, fun r' C' hC' h' =>
      (isEquivalent_iff_exists_equiv hC hC').1 (.trans _ _ _ (.symm _ _ h1) h')⟩
  induction S using Multiset.induction with
  | empty => exact ⟨0, Fin.elim0, ⟨fun a => a.elim0, fun a => a.elim0⟩, fun U => .refl _⟩
  | cons c S ih =>
    obtain ⟨r, C, hC, h⟩ := ih fun d hd => hS d (Multiset.mem_cons_of_mem hd)
    obtain ⟨s, D, hD, h'⟩ := exists_insert hC (hS c (Multiset.mem_cons_self ..))
    refine ⟨s, D, hD, fun U => .trans _ _ _ ?_ (h' U)⟩
    have h1 := h (c ::ₘ U)
    rwa [Multiset.add_cons, Multiset.add_cons, ← Multiset.cons_add] at h1

end BorderedFloer
