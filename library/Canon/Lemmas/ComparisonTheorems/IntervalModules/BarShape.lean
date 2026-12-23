import Canon.Lemmas.ComparisonTheorems.IntervalModules.RigidObjects

/-!
# The two-sided bar construction in the shape of two modules

The two-sided bar construction sends `[a]` to the monotone map from `[a + 2]` to `[2]` with the
values `0, 1, …, 1, 2`.  This is a fully faithful functor, and its image consists of the maps
without jumps that take the values `0` and `2` exactly once.

## Main results

* `ComparisonTheorems.IntervalModules.full_bar`, `ComparisonTheorems.IntervalModules.faithful_bar`
* `ComparisonTheorems.IntervalModules.essImage_bar_iff`: the image.
* `ComparisonTheorems.IntervalModules.isInertMap_iff`: a map is inert if it preserves successors.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.DeltaN

namespace ComparisonTheorems.IntervalModules

variable {a b : ℕ}

theorem barCellFun_eq_zero_iff {i : Fin (a + 3)} : barCellFun a i = 0 ↔ i = 0 := by
  induction i using Fin.cases with
  | zero => exact iff_of_true (barCellFun_zero a) rfl
  | succ i =>
    refine iff_of_false ?_ (Fin.succ_ne_zero i)
    induction i using Fin.lastCases with
    | last => exact (barCellFun_last a).trans_ne (by decide)
    | cast i => exact (barCellFun_mid a i).trans_ne (by decide)

theorem barCellFun_eq_two_iff {i : Fin (a + 3)} :
    barCellFun a i = 2 ↔ i = (Fin.last (a + 1)).succ := by
  induction i using Fin.cases with
  | zero => exact iff_of_false ((barCellFun_zero a).trans_ne (by decide)) (Fin.succ_ne_zero _).symm
  | succ i =>
    induction i using Fin.lastCases with
    | last => exact iff_of_true (barCellFun_last a) rfl
    | cast i =>
      exact iff_of_false ((barCellFun_mid a i).trans_ne (by decide))
        fun h => i.castSucc_lt_last.ne (Fin.succ_injective _ h)

theorem barCellFun_eq_one_iff {i : Fin (a + 3)} :
    barCellFun a i = 1 ↔ ∃ l : Fin (a + 1), l.castSucc.succ = i := by
  refine ⟨fun h => ?_, fun ⟨l, hl⟩ => hl ▸ barCellFun_mid a l⟩
  induction i using Fin.cases with
  | zero => exact absurd ((barCellFun_zero a).symm.trans h) (by decide)
  | succ i =>
    induction i using Fin.lastCases with
    | last => exact absurd ((barCellFun_last a).symm.trans h) (by decide)
    | cast i => exact ⟨i, rfl⟩

/-- A monotone map that keeps the values `0`, `1` and `2` is a shifted copy. -/
theorem exists_barFun_eq (g : Fin (a + 3) →o Fin (b + 3))
    (hg : ∀ i, barCellFun b (g i) = barCellFun a i) : ∃ f, barFun f = g := by
  choose f hf using fun l => barCellFun_eq_one_iff.1 ((hg _).trans (barCellFun_mid a l))
  refine ⟨⟨f, fun x y h => ?_⟩, OrderHom.ext _ _ (funext fun i => ?_)⟩
  · rw [← Fin.castSucc_le_castSucc_iff, ← Fin.succ_le_succ_iff, hf, hf]
    exact g.monotone (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 h))
  · induction i using Fin.cases with
    | zero => exact (barCellFun_eq_zero_iff.1 ((hg 0).trans (barCellFun_zero a))).symm
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        exact (barFun_last _).trans
          (barCellFun_eq_two_iff.1 ((hg _).trans (barCellFun_last a))).symm
      | cast i => exact (barFun_mid _ i).trans (hf i)

/-- The two-sided bar construction is full. -/
theorem full_bar : bar.{u}.Full := by
  refine ⟨fun {X Y} g => ?_⟩
  obtain ⟨f, hf⟩ := exists_barFun_eq (g.hom.left 0).toOrderHom fun i =>
    congrArg (fun h : (bar.obj X).obj.left ⟶ DeltaN.of.{u} DeltaN.two => (h 0).toOrderHom i)
      (Over.w g.hom)
  refine ⟨fun k => Subsingleton.elim 0 k ▸ SimplexCategory.mkHom f, ?_⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (funext fun k => ?_))
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact SimplexCategory.Hom.ext _ _ hf

/-- The two-sided bar construction is faithful. -/
theorem faithful_bar : bar.{u}.Faithful := by
  refine ⟨fun {X Y} f g h => funext fun k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  have hl : barFun (f 0).toOrderHom l.castSucc.succ = barFun (g 0).toOrderHom l.castSucc.succ :=
    congrArg (fun h : bar.obj X ⟶ bar.obj Y => (h.hom.left 0).toOrderHom l.castSucc.succ) h
  rw [barFun_mid, barFun_mid] at hl
  exact Fin.castSucc_injective _ (Fin.succ_injective _ hl)

/-- A monotone map to `{0, 1, 2}` that takes the values `0` and `2` exactly once is that of the
two-sided bar construction. -/
theorem eq_barCellFun (φ : Fin (a + 3) →o Fin 3) (h₀ : ∃! i, φ i = 0) (h₂ : ∃! i, φ i = 2) :
    φ = barCellFun a := by
  have hz : φ 0 = 0 :=
    Fin.le_zero_iff.1 ((φ.monotone (Fin.zero_le _)).trans h₀.exists.choose_spec.le)
  have hl : φ (Fin.last (a + 1)).succ = 2 :=
    le_antisymm (Fin.le_last _) (h₂.exists.choose_spec.ge.trans (φ.monotone (Fin.le_last _)))
  refine OrderHom.ext _ _ (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact hz
  | succ i =>
    induction i using Fin.lastCases with
    | last => exact hl.trans (barCellFun_last a).symm
    | cast i =>
      have h₀' : φ i.castSucc.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (h₀.unique h hz)
      have h₂' : φ i.castSucc.succ ≠ 2 := fun h =>
        i.castSucc_lt_last.ne (Fin.succ_injective _ (h₂.unique h hl))
      rw [barCellFun_mid]
      omega

/-- A monotone map to `{0, 1, 2}` without jumps that takes the values `0` and `2` has at least two
steps. -/
theorem two_le_of_values (φ : Fin (a + 1) →o Fin 3)
    (hφ : ∀ i : Fin a, (φ i.succ : ℕ) ≤ φ i.castSucc + 1) {i₀ i₂ : Fin (a + 1)} (h₀ : φ i₀ = 0)
    (h₂ : φ i₂ = 2) : 2 ≤ a := by
  have hz : φ 0 = 0 := Fin.le_zero_iff.1 ((φ.monotone (Fin.zero_le _)).trans h₀.le)
  have hl : φ (Fin.last a) = 2 := le_antisymm (Fin.le_last _) (h₂.ge.trans (φ.monotone i₂.le_last))
  match a with
  | 0 => exact absurd (hz.symm.trans hl) (by decide)
  | 1 =>
    have h : (φ (Fin.last 1) : ℕ) ≤ φ 0 + 1 := hφ 0
    rw [hl, hz] at h
    exact absurd h (by decide)
  | a + 2 => exact Nat.le_add_left 2 a

/-- The image of the two-sided bar construction consists of the maps without jumps that take the
values `0` and `2` exactly once. -/
theorem essImage_bar_iff (X : CellOver.{u} two) :
    bar.essImage X ↔
      (∃! i, (X.obj.hom 0).toOrderHom i = 0) ∧ ∃! i, (X.obj.hom 0).toOrderHom i = 2 := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    have h i : (X.obj.hom 0).toOrderHom ((e.hom.hom.left 0).toOrderHom i) = barCellFun _ i :=
      hom_app_left e.hom.hom i
    have h' i : barCellFun _ ((e.inv.hom.left 0).toOrderHom i) = (X.obj.hom 0).toOrderHom i :=
      hom_app_left e.inv.hom i
    have he i : (e.hom.hom.left 0).toOrderHom ((e.inv.hom.left 0).toOrderHom i) = i :=
      congrArg (fun f : X ⟶ X => (f.hom.left 0).toOrderHom i) e.inv_hom_id
    refine ⟨⟨_, (h 0).trans (barCellFun_zero _), fun i hi => ?_⟩,
      ⟨_, (h _).trans (barCellFun_last _), fun i hi => ?_⟩⟩
    · exact (he i).symm.trans (congrArg _ (barCellFun_eq_zero_iff.1 ((h' i).trans hi)))
    · exact (he i).symm.trans (congrArg _ (barCellFun_eq_two_iff.1 ((h' i).trans hi)))
  · rintro ⟨h₀, h₂⟩
    obtain ⟨⟨⟨L⟩, ⟨⟨⟩⟩, f⟩, hX⟩ := X
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = fun _ => ⦋m⦌ :=
      ⟨(L 0).len, funext fun k => by rw [Subsingleton.elim k 0]⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (two_le_of_values (f 0).toOrderHom (hX 0)
      h₀.exists.choose_spec h₂.exists.choose_spec)
    have h := eq_barCellFun (f 0).toOrderHom h₀ h₂
    refine ⟨DeltaN.of fun _ => ⦋a⦌, ⟨eqToIso (ObjectProperty.FullSubcategory.ext ?_)⟩⟩
    refine congrArg (fun f : (DeltaN.of.{u} fun _ => ⦋a + 2⦌) ⟶ DeltaN.of DeltaN.two => Over.mk f)
      (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact SimplexCategory.Hom.ext _ _ h.symm

/-- A monotone map is the inclusion of an interval exactly when it preserves successors. -/
theorem isInertMap_iff {a b : SimplexCategory} (f : a ⟶ b) :
    IsInertMap f ↔ ∀ i : Fin a.len, (f.toOrderHom i.succ : ℕ) = f.toOrderHom i.castSucc + 1 := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · rw [h i.succ, h i.castSucc]
    rfl
  · induction i using Fin.induction with
    | zero => rfl
    | succ i hi => rw [h i, hi]; rfl

end ComparisonTheorems.IntervalModules
