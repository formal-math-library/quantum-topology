import Mathlib.CategoryTheory.Subfunctor.OfSection
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Small subfunctors retracting the countable ones

In a functor to types on a small category every small subfunctor lies in a small one onto which
every countable subfunctor retracts, keeping the elements they share.  So whatever holds in the
functor by countably many elements over some given ones holds by elements of the small subfunctor:
it is an elementary substructure for such existence statements.  It is the union of a chain of
length `ω₁`, which adds at each stage one representative for each pattern of a countable
subfunctor over the stage.

## Main definitions

* `CobordismLurie.AnyUniverse.RetractsCountable Y`: countable subfunctors retract onto `Y`.

## Main results

* `CobordismLurie.AnyUniverse.exists_retractsCountable`: such small subfunctors are cofinal.
-/

universe u

open CategoryTheory Ordinal

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {C : Type} [SmallCategory C] {F : C ⥤ Type u}

/-- **Countable subfunctors retract onto `Y`**: each maps to `Y` by a natural map which fixes its
elements lying in `Y`. -/
def RetractsCountable (Y : Subfunctor F) : Prop :=
  ∀ Z : Subfunctor F, (∀ c, (Z.obj c).Countable) →
    ∃ r : Z.toFunctor ⟶ Y.toFunctor, ∀ (c : C) (x : Z.toFunctor.obj c), x.1 ∈ Y.obj c →
      (r.app c x).1 = x.1

/-- A numbering of the elements of a countable subfunctor. -/
structure Numbering (Z : Subfunctor F) where
  /-- The number of an element. -/
  num : ∀ c, Z.obj c → ℕ
  /-- Different elements have different numbers. -/
  injective : ∀ c, Function.Injective (num c)

/-- Countable subfunctors have numberings. -/
theorem nonempty_numbering {Z : Subfunctor F} (h : ∀ c, (Z.obj c).Countable) :
    Nonempty (Numbering Z) := by
  choose f hf using fun c ↦
    (@exists_injective_nat (Z.obj c) (Set.countable_coe_iff.2 (h c)))
  exact ⟨⟨f, hf⟩⟩

/-- The possible patterns of countable subfunctors over `Y`: the numbers used, the action on them
and the elements of `Y` among them. -/
abbrev Pattern (Y : Subfunctor F) : Type u :=
  (C → Set ℕ) × (∀ c c' : C, (c ⟶ c') → ℕ → ℕ) × (∀ c, ℕ → Option (Y.obj c))

variable {Y : Subfunctor F}

open Classical in
/-- The pattern over `Y` of a numbered subfunctor. -/
def Numbering.pattern {Z : Subfunctor F} (e : Numbering Z) (Y : Subfunctor F) : Pattern Y :=
  ⟨fun c ↦ Set.range (e.num c),
    fun c c' f i ↦ if h : ∃ x, e.num c x = i then e.num c' ⟨F.map f h.choose.1,
      Z.map f h.choose.2⟩ else 0,
    fun c i ↦ if h : ∃ x, e.num c x = i ∧ x.1 ∈ Y.obj c then some ⟨h.choose.1, h.choose_spec.2⟩
      else none⟩

/-- The action in a pattern is that of the functor. -/
theorem Numbering.pattern_act {Z : Subfunctor F} (e : Numbering Z) (Y : Subfunctor F) {c c' : C}
    (f : c ⟶ c') (x : Z.obj c) :
    (e.pattern Y).2.1 c c' f (e.num c x) = e.num c' ⟨F.map f x.1, Z.map f x.2⟩ := by
  have h : ∃ x', e.num c x' = e.num c x := ⟨x, rfl⟩
  refine (dif_pos h).trans ?_
  congr 1
  exact Subtype.ext (congrArg (F.map f) (congrArg Subtype.val (e.injective c h.choose_spec)))

/-- A pattern records the elements of `Y`. -/
theorem Numbering.pattern_mark {Z : Subfunctor F} (e : Numbering Z) (Y : Subfunctor F) {c : C}
    (x : Z.obj c) (hx : x.1 ∈ Y.obj c) :
    (e.pattern Y).2.2 c (e.num c x) = some ⟨x.1, hx⟩ := by
  have h : ∃ x', e.num c x' = e.num c x ∧ x'.1 ∈ Y.obj c := ⟨x, rfl, hx⟩
  refine (dif_pos h).trans (congrArg some (Subtype.ext ?_))
  exact (congrArg Subtype.val (e.injective c h.choose_spec.1) :)

/-- A recorded element is the element with that number. -/
theorem Numbering.of_pattern_mark {Z : Subfunctor F} (e : Numbering Z) {Y : Subfunctor F} {c : C}
    (x : Z.obj c) {y : Y.obj c} (h : (e.pattern Y).2.2 c (e.num c x) = some y) : x.1 = y.1 := by
  dsimp only [Numbering.pattern] at h
  split at h
  · next h' =>
    rw [← Option.some.inj h]
    exact congrArg Subtype.val (e.injective c h'.choose_spec.1).symm
  · simp at h

/-- Subfunctors with one pattern over `Y` map to one another fixing their elements in `Y`. -/
theorem exists_map_of_pattern_eq {Z Z' : Subfunctor F} (e : Numbering Z) (e' : Numbering Z')
    (h : e.pattern Y = e'.pattern Y) :
    ∃ r : Z.toFunctor ⟶ Z'.toFunctor, ∀ (c : C) (x : Z.toFunctor.obj c), x.1 ∈ Y.obj c →
      (r.app c x).1 = x.1 := by
  have hr : ∀ c (x : Z.obj c), ∃ x' : Z'.obj c, e'.num c x' = e.num c x := fun c x ↦
    Set.mem_range.1 (show e.num c x ∈ Set.range (e'.num c) by
      show e.num c x ∈ (e'.pattern Y).1 c
      rw [← h]
      exact Set.mem_range_self x)
  choose φ hφ using hr
  refine ⟨{ app := fun c ↦ ↾fun x ↦ φ c x, naturality := fun c c' f ↦ ?_ }, fun c x hx ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x ↦ e'.injective c' ?_
    have h₁ := (e.pattern_act Y f x).symm.trans
      (congrFun (congrFun (congrFun (congrFun (congrArg (fun p ↦ p.2.1) h) c) c') f) _)
    exact (hφ c' _).trans (h₁.trans ((congrArg _ (hφ c x).symm).trans (e'.pattern_act Y f _)))
  · refine e'.of_pattern_mark (φ c x) (y := ⟨x.1, hx⟩) ?_
    rw [hφ c x, ← h]
    exact e.pattern_mark Y x hx

/-- The patterns which occur. -/
abbrev Occurring (Y : Subfunctor F) : Type u :=
  {p : Pattern Y // ∃ (Z : Subfunctor F) (e : Numbering Z), e.pattern Y = p}

/-- The next stage: one subfunctor for each pattern which occurs is added. -/
def nextStage (Y : Subfunctor F) : Subfunctor F :=
  Y ⊔ ⨆ p : Occurring Y, p.2.choose

/-- A numbered subfunctor is countable. -/
theorem Numbering.countable {Z : Subfunctor F} (e : Numbering Z) (c : C) :
    (Z.obj c).Countable :=
  Set.countable_coe_iff.1 (e.injective c).countable

/-- The next stage of a small subfunctor is small. -/
theorem small_nextStage (hY : ∀ c, Small.{0} (Y.obj c)) (c : C) :
    Small.{0} ((nextStage Y).obj c) := by
  have := hY
  have : ∀ c, Small.{0} (Option (Y.obj c)) := fun c ↦
    small_of_injective (Equiv.optionEquivSumPUnit.{0, u} (Y.obj c)).injective
  have : ∀ c, Small.{0} (ℕ → Option (Y.obj c)) := fun c ↦ small_Pi _
  have : Small.{0} (∀ c, ℕ → Option (Y.obj c)) := small_Pi _
  have : Small.{0} (Pattern Y) := inferInstance
  have : ∀ p : Occurring Y, Small.{0} (p.2.choose.obj c) := fun p ↦ by
    have := Set.countable_coe_iff.2 (p.2.choose_spec.choose.countable c)
    exact Countable.toSmall _
  rw [nextStage, Subfunctor.max_obj, Subfunctor.iSup_obj]
  infer_instance

/-- The chain. -/
def stage (Y : Subfunctor F) : Ordinal.{0} → Subfunctor F :=
  wellFounded_lt.fix fun o IH ↦ Y ⊔ ⨆ b : Set.Iio o, nextStage (IH b.1 b.2)

/-- A stage is the first one with the successors of those before it. -/
theorem stage_eq (Y : Subfunctor F) (o : Ordinal.{0}) :
    stage Y o = Y ⊔ ⨆ b : Set.Iio o, nextStage (stage Y b.1) :=
  wellFounded_lt.fix_eq _ o

/-- The stages are small. -/
theorem small_stage (hY : ∀ c, Small.{0} (Y.obj c)) (o : Ordinal.{0}) :
    ∀ c, Small.{0} ((stage Y o).obj c) := by
  induction o using WellFoundedLT.induction with
  | _ o IH =>
    intro c
    have := hY
    have : ∀ b : Set.Iio o, Small.{0} ((nextStage (stage Y b.1)).obj c) := fun b ↦
      small_nextStage (IH b.1 b.2) c
    rw [stage_eq, Subfunctor.max_obj, Subfunctor.iSup_obj]
    infer_instance

/-- Later stages contain the successors of earlier ones. -/
theorem nextStage_le_stage (Y : Subfunctor F) {b o : Ordinal.{0}} (h : b < o) :
    nextStage (stage Y b) ≤ stage Y o := by
  rw [stage_eq Y o]
  exact le_sup_of_le_right
    (le_iSup (fun b : Set.Iio o ↦ nextStage (stage Y b.1)) ⟨b, h⟩)

/-- The stages increase. -/
theorem stage_mono (Y : Subfunctor F) {b o : Ordinal.{0}} (h : b ≤ o) :
    stage Y b ≤ stage Y o := by
  obtain rfl | h := h.eq_or_lt
  · rfl
  · exact le_sup_left.trans (nextStage_le_stage Y h)

/-- The union of the chain. -/
def chainUnion (Y : Subfunctor F) : Subfunctor F := ⨆ o : Set.Iio ω₁, stage Y o.1

variable [Countable C]

/-- Countable subfunctors retract onto the union of the chain. -/
theorem retractsCountable_chainUnion (Y : Subfunctor F) : RetractsCountable (chainUnion Y) := by
  classical
  intro Z hZ
  have : ∀ c, Countable (Z.obj c) := fun c ↦ Set.countable_coe_iff.2 (hZ c)
  -- the shared elements lie in one stage
  let o : (Σ c, Z.obj c) → Ordinal.{0} := fun p ↦
    if h : ∃ b, b < ω₁ ∧ p.2.1 ∈ (stage Y b).obj p.1 then h.choose else 0
  have ho : ⨆ p, o p < ω₁ := Ordinal.iSup_lt_omega_one fun p ↦ by
    dsimp only [o]
    split_ifs with h
    exacts [h.choose_spec.1, Ordinal.omega_pos 1]
  let b : Ordinal.{0} := ⨆ p, o p
  have hb : ∀ c (x : Z.obj c), x.1 ∈ (chainUnion Y).obj c → x.1 ∈ (stage Y b).obj c := by
    intro c x hx
    simp only [chainUnion, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨⟨b', hb'⟩, hx⟩ := hx
    have h : ∃ b, b < ω₁ ∧ x.1 ∈ (stage Y b).obj c := ⟨b', hb', hx⟩
    have e : o ⟨c, x⟩ = h.choose := dif_pos h
    exact stage_mono Y (e ▸ Ordinal.le_iSup o ⟨c, x⟩) c h.choose_spec.2
  obtain ⟨e⟩ := nonempty_numbering hZ
  let p : Occurring (stage Y b) := ⟨e.pattern _, Z, e, rfl⟩
  obtain ⟨r, hr⟩ := exists_map_of_pattern_eq e p.2.choose_spec.choose
    p.2.choose_spec.choose_spec.symm
  have hle : p.2.choose ≤ chainUnion Y := by
    have h₁ : p.2.choose ≤ nextStage (stage Y b) :=
      le_sup_of_le_right (le_iSup (fun q : Occurring (stage Y b) ↦ q.2.choose) p)
    exact h₁.trans ((nextStage_le_stage Y (Order.lt_succ b)).trans
      (le_iSup (fun o : Set.Iio ω₁ ↦ stage Y o.1)
        ⟨Order.succ b, (Cardinal.isSuccLimit_omega 1).succ_lt ho⟩))
  exact ⟨r ≫ Subfunctor.homOfLe hle, fun c x hx ↦ hr c x (hb c x hx)⟩

/-- **Small subfunctors onto which countable ones retract are cofinal.** -/
theorem exists_retractsCountable (Y : Subfunctor F) (hY : ∀ c, Small.{0} (Y.obj c)) :
    ∃ Y' : Subfunctor F, Y ≤ Y' ∧ (∀ c, Small.{0} (Y'.obj c)) ∧ RetractsCountable Y' := by
  refine ⟨chainUnion Y, ?_, fun c ↦ ?_, retractsCountable_chainUnion Y⟩
  · refine le_trans ?_ (le_iSup (fun o : Set.Iio ω₁ ↦ stage Y o.1) ⟨0, Ordinal.omega_pos 1⟩)
    rw [stage_eq]
    exact le_sup_left
  · have : ∀ o : Set.Iio (ω₁ : Ordinal.{0}), Small.{0} ((stage Y o.1).obj c) := fun o ↦
      small_stage hY o.1 c
    rw [chainUnion, Subfunctor.iSup_obj]
    infer_instance

end CobordismLurie.AnyUniverse
