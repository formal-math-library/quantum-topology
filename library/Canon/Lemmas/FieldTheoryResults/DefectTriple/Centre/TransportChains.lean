/-
The chains of standard families that come from the shape of an action.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionShapes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.GuardedChains

/-!
# Free chains of standard families and shapes of actions

A chain of standard families without a null arrow between families with algebra points, whose
last family is not empty, comes from the shape of an action with the algebra colour and the empty
family, and comes from it in one way only unless all its families are module colours.  Indeed
after an algebra point only one kind of arrow keeps it, and a module colour after the pair is
reached by the projection or by the action.

## Main results

* `FieldTheoryResults.DefectTriple.range_transportNerve_le_free`.
* `FieldTheoryResults.DefectTriple.mem_range_transportNerve`.
* `FieldTheoryResults.DefectTriple.eq_or_isModule_of_transportNerve_eq`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.NerveChain
  InfinityCat.NullSplit ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open StandardFamily (IsWithoutAlgebra KeepsAlgebra eq_cases)

/-- The chains of standard families of the shape of an action. -/
abbrev transportNerve : nerve TransportNode.{u} ⟶ nerve StandardFamily.{u} :=
  orderNerveMap TransportNode.toStandard

namespace StandardFamily

/-- A morphism kills the algebra point. -/
def Kills {X Y : StandardFamily.{u}} (f : X ⟶ Y) : Prop :=
  ∀ i, i ∉ (SmallFamily.points X.obj).2 → (SmallFamily.onPoints f.hom).map i = none

/-- Morphisms that keep the algebra point agree. -/
theorem KeepsAlgebra.hom_ext {X Y : StandardFamily.{u}} {f g : X ⟶ Y} (hf : KeepsAlgebra f)
    (hg : KeepsAlgebra g) : f = g := by
  refine ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_algebra fun i hi => ?_)
  obtain ⟨j, hj, ej⟩ := hf i hi
  obtain ⟨k, hk, ek⟩ := hg i hi
  rw [ej, ek, Y.obj.property j k (iff_of_false hj hk)]

/-- Morphisms to the module colour agree when both kill the algebra point or neither does. -/
theorem hom_ext_of_kills {X : StandardFamily.{u}} {f g : X ⟶ module}
    (h : Kills f ↔ Kills g) : f = g := by
  refine ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_algebra fun i hi => ?_)
  have key : ∀ (a : X ⟶ module), Kills a ↔ (SmallFamily.onPoints a.hom).map i = none :=
    fun a => ⟨fun ha => ha i hi, fun ha k hk => by
      rwa [X.obj.property k i (iff_of_false hk hi)]⟩
  rw [key, key] at h
  rcases hf : (SmallFamily.onPoints f.hom).map i with _ | (j : Fin 1)
  · exact (h.1 hf).symm
  · rcases hg : (SmallFamily.onPoints g.hom).map i with _ | (k : Fin 1)
    · exact absurd ((h.2 hg).symm.trans hf) (by simp)
    · rw [Subsingleton.elim (α := Fin 1) j k]

/-- The algebra colour does not map to the module colour. -/
theorem isEmpty_hom_algebra_module : IsEmpty (algebra.{u} ⟶ module) :=
  ⟨fun f => by
    obtain ⟨l, s, -, hs, -⟩ :=
      (SmallFamily.onPoints f.hom).exists_fibre_eq (j := (0 : Fin 1)) (Set.mem_univ _)
    exact hs.elim⟩

/-- The algebra colour does not map to the pair. -/
theorem isEmpty_hom_algebra_pair : IsEmpty (algebra.{u} ⟶ pair) :=
  ⟨fun f => by
    obtain ⟨l, s, -, hs, -⟩ :=
      (SmallFamily.onPoints f.hom).exists_fibre_eq (j := (1 : Fin 2)) (Set.mem_singleton _)
    exact hs.elim⟩

/-- The empty family does not map to the module colour. -/
theorem isEmpty_hom_empty_module : IsEmpty (empty.{u} ⟶ module) :=
  ⟨fun f => by
    obtain ⟨l, s, -, -, -⟩ :=
      (SmallFamily.onPoints f.hom).exists_fibre_eq (j := (0 : Fin 1)) (Set.mem_univ _)
    exact Fin.elim0 s⟩

/-- The empty family does not map to the pair. -/
theorem isEmpty_hom_empty_pair : IsEmpty (empty.{u} ⟶ pair) :=
  ⟨fun f => by
    obtain ⟨l, s, -, -, -⟩ :=
      (SmallFamily.onPoints f.hom).exists_fibre_eq (j := (1 : Fin 2)) (Set.mem_singleton _)
    exact Fin.elim0 s⟩

/-- An arrow between families with algebra points is null exactly when it does not keep them. -/
theorem isNull_iff {X Y : StandardFamily.{u}} (hX : ¬ IsWithoutAlgebra X)
    (hY : ¬ IsWithoutAlgebra Y) (f : X ⟶ Y) :
    IsNull IsWithoutAlgebra (Arrow.mk f) ↔ ¬ KeepsAlgebra f :=
  exists_fac_iff hX hY f

end StandardFamily

namespace TransportNode

/-- The place is one of the module colour. -/
def IsModule (a : TransportNode.{u}) : Prop :=
  a ≠ some TransportSlot.pair ∧ a ≠ some TransportSlot.algebra ∧ a ≠ some TransportSlot.empty

/-- The module colour is a place of the module colour. -/
theorem isModule_none : IsModule.{u} none :=
  ⟨nofun, nofun, nofun⟩

/-- The end of the projection is one. -/
theorem isModule_projected : IsModule.{u} (some .projected) :=
  ⟨nofun, nofun, nofun⟩

/-- The end of the action is one. -/
theorem isModule_acted : IsModule.{u} (some .acted) :=
  ⟨nofun, nofun, nofun⟩

/-- The places of the module colour go to the module colour, the others to others. -/
theorem isModule_iff (a : TransportNode.{u}) : a.IsModule ↔ family a = StandardFamily.module := by
  constructor
  · intro h
    rcases a with _ | s
    · rfl
    · cases s <;>
        first
          | rfl
          | exact absurd rfl h.1
          | exact absurd rfl h.2.1
          | exact absurd rfl h.2.2
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact StandardFamily.not_isWithoutAlgebra_pair
        ((show StandardFamily.pair = StandardFamily.module from h) ▸
          StandardFamily.isWithoutAlgebra_module)
    · exact StandardFamily.not_isWithoutAlgebra_algebra
        ((show StandardFamily.algebra = StandardFamily.module from h) ▸
          StandardFamily.isWithoutAlgebra_module)
    · exact (Nat.zero_ne_one (congrArg (fun X : StandardFamily.{u} =>
        (SmallFamily.points X.obj).1) h :)).elim

/-- Two places with one family are equal or both of the module colour. -/
theorem eq_or_isModule_of_family_eq {a b : TransportNode.{u}} (h : family a = family b) :
    a = b ∨ a.IsModule ∧ b.IsModule := by
  by_cases ha : a.IsModule
  · exact Or.inr ⟨ha, (isModule_iff b).2 (h.symm.trans ((isModule_iff a).1 ha))⟩
  · have hb : ¬ b.IsModule := fun hb => ha ((isModule_iff a).2 (h.trans ((isModule_iff b).1 hb)))
    refine Or.inl ?_
    have hn := congrArg (fun X : StandardFamily.{u} => (SmallFamily.points X.obj).1) h
    rcases a with _ | s
    · exact absurd isModule_none ha
    rcases b with _ | t
    · exact absurd isModule_none hb
    cases s <;> cases t <;>
      first
        | rfl
        | exact absurd isModule_projected ha
        | exact absurd isModule_acted ha
        | exact absurd isModule_projected hb
        | exact absurd isModule_acted hb
        | exact absurd (show (2 : ℕ) = 1 from hn) (by decide)
        | exact absurd (show (1 : ℕ) = 2 from hn) (by decide)
        | exact absurd (show (2 : ℕ) = 0 from hn) (by decide)
        | exact absurd (show (0 : ℕ) = 2 from hn) (by decide)
        | exact absurd (show (1 : ℕ) = 0 from hn) (by decide)
        | exact absurd (show (0 : ℕ) = 1 from hn) (by decide)

/-- The arrows to the algebra colour and the identities keep the algebra point. -/
theorem keepsAlgebra_hom {a b : TransportNode.{u}} (h : a ≤ b)
    (ha : ¬ IsWithoutAlgebra (family a)) (hb : ¬ IsWithoutAlgebra (family b)) :
    KeepsAlgebra (hom a b h) := by
  rcases a with _ | s
  · exact absurd StandardFamily.isWithoutAlgebra_module ha
  rcases b with _ | t
  · exact absurd StandardFamily.isWithoutAlgebra_module hb
  cases s <;> cases t <;>
    first
      | exact absurd StandardFamily.isWithoutAlgebra_module ha
      | exact absurd StandardFamily.isWithoutAlgebra_empty ha
      | exact absurd StandardFamily.isWithoutAlgebra_module hb
      | exact absurd StandardFamily.isWithoutAlgebra_empty hb
      | exact absurd (WithBot.coe_le_coe.1 h) (by decide)
      | exact StandardFamily.keepsAlgebra_id _
      | (intro i hi
         change Fin 2 at i
         rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
         · exact ⟨(0 : Fin 1), Set.notMem_empty _, rfl⟩
         · exact absurd (Set.mem_singleton _) hi)

/-- The projection kills the algebra point and the action does not. -/
theorem kills_hom
    (h₁ : (WithBot.some TransportSlot.pair : TransportNode.{u}) ≤ WithBot.some .projected)
    (h₂ : (WithBot.some TransportSlot.pair : TransportNode.{u}) ≤ WithBot.some .acted) :
    StandardFamily.Kills (hom _ _ h₁) ∧ ¬ StandardFamily.Kills (hom _ _ h₂) := by
  refine ⟨fun (i : Fin 2) hi => ?_, fun h => ?_⟩
  · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · rfl
    · exact absurd (Set.mem_singleton _) hi
  · exact nomatch (show (some (0 : Fin 1) : Option (Fin 1)) = none from h (0 : Fin 2)
      fun e => absurd (Set.mem_singleton_iff.1 e) (zero_ne_one (α := Fin 2)))

end TransportNode

variable {n : ℕ}

/-- The chains of the shape of an action have no null arrow between families with algebra
points. -/
theorem range_transportNerve_le_free :
    Subcomplex.range transportNerve.{u} ≤
      free (fun X : StandardFamily.{u} => IsWithoutAlgebra X) := by
  rintro ⟨⟨m⟩⟩ _ ⟨s, rfl⟩ i j h hi hj
  exact fun hnull => (StandardFamily.isNull_iff hi hj _).1 hnull
    (TransportNode.keepsAlgebra_hom (leOfHom (s.map (homOfLE h))) hi hj)

variable (x : ComposableArrows StandardFamily.{u} n)

open Classical in
/-- The place of a position of a chain: a module colour after the pair is the end of the
projection or of the action. -/
def transportPlace (i : Fin (n + 1)) : TransportNode.{u} :=
  if x.obj i = StandardFamily.pair then some .pair
  else if x.obj i = StandardFamily.algebra then some .algebra
  else if x.obj i = StandardFamily.empty then some .empty
  else if ∃ (k : Fin (n + 1)) (h : k ≤ i), x.obj k = StandardFamily.pair ∧
      StandardFamily.Kills (x.map (homOfLE h)) then some .projected
  else if ∃ (k : Fin (n + 1)), k ≤ i ∧ x.obj k = StandardFamily.pair then some .acted
  else none

/-- The four standard families are distinct. -/
theorem StandardFamily.ne_of_cases :
    StandardFamily.empty.{u} ≠ StandardFamily.algebra ∧
    StandardFamily.empty.{u} ≠ StandardFamily.module ∧
    StandardFamily.empty.{u} ≠ StandardFamily.pair ∧
    StandardFamily.algebra.{u} ≠ StandardFamily.module ∧
    StandardFamily.algebra.{u} ≠ StandardFamily.pair ∧
    StandardFamily.module.{u} ≠ StandardFamily.pair := by
  have hn : ∀ {X Y : StandardFamily.{u}}, X = Y →
      (SmallFamily.points X.obj).1 = (SmallFamily.points Y.obj).1 := fun h => h ▸ rfl
  refine ⟨fun h => absurd (show (0 : ℕ) = 1 from hn h) (by decide),
    fun h => absurd (show (0 : ℕ) = 1 from hn h) (by decide),
    fun h => absurd (show (0 : ℕ) = 2 from hn h) (by decide),
    fun h => StandardFamily.not_isWithoutAlgebra_algebra
      (h ▸ StandardFamily.isWithoutAlgebra_module),
    fun h => absurd (show (1 : ℕ) = 2 from hn h) (by decide),
    fun h => absurd (show (1 : ℕ) = 2 from hn h) (by decide)⟩

/-- The place of a position is over its family, and is the end of the projection or of the
action where those are. -/
theorem transportPlace_spec (i : Fin (n + 1)) :
    (x.obj i = StandardFamily.pair ∧ transportPlace x i = some .pair) ∨
    (x.obj i = StandardFamily.algebra ∧ transportPlace x i = some .algebra) ∨
    (x.obj i = StandardFamily.empty ∧ transportPlace x i = some .empty) ∨
    (x.obj i = StandardFamily.module ∧
      ((transportPlace x i = none ∧ ∀ k ≤ i, x.obj k ≠ StandardFamily.pair) ∨
        (transportPlace x i = some .projected ∧ ∃ (k : Fin (n + 1)) (h : k ≤ i),
          x.obj k = StandardFamily.pair ∧ StandardFamily.Kills (x.map (homOfLE h))) ∨
        (transportPlace x i = some .acted ∧ (∃ k ≤ i, x.obj k = StandardFamily.pair) ∧
          ∀ (k : Fin (n + 1)) (h : k ≤ i), x.obj k = StandardFamily.pair →
            ¬ StandardFamily.Kills (x.map (homOfLE h))))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := StandardFamily.ne_of_cases.{u}
  rcases eq_cases (x.obj i) with e | e | e | e
  · refine Or.inr (Or.inr (Or.inl ⟨e, ?_⟩))
    exact (if_neg fun h => h₃ (e.symm.trans h)).trans
      ((if_neg fun h => h₁ (e.symm.trans h)).trans (if_pos e))
  · refine Or.inr (Or.inl ⟨e, ?_⟩)
    exact (if_neg fun h => h₅ (e.symm.trans h)).trans (if_pos e)
  · refine Or.inr (Or.inr (Or.inr ⟨e, ?_⟩))
    let hE := (if_neg fun h => h₆ (e.symm.trans h) : transportPlace x i = _).trans
      ((if_neg fun h => h₄.symm (e.symm.trans h)).trans
        (if_neg fun h => h₂.symm (e.symm.trans h)))
    by_cases hk : ∃ (k : Fin (n + 1)) (h : k ≤ i), x.obj k = StandardFamily.pair ∧
        StandardFamily.Kills (x.map (homOfLE h))
    · exact Or.inr (Or.inl ⟨hE.trans (if_pos hk), hk⟩)
    by_cases hp : ∃ (k : Fin (n + 1)), k ≤ i ∧ x.obj k = StandardFamily.pair
    · exact Or.inr (Or.inr ⟨hE.trans ((if_neg hk).trans (if_pos hp)), hp,
        fun k h hxk hkill => hk ⟨k, h, hxk, hkill⟩⟩)
    · exact Or.inl ⟨hE.trans ((if_neg hk).trans (if_neg hp)), fun k h hxk => hp ⟨k, h, hxk⟩⟩
  · exact Or.inl ⟨e, if_pos e⟩

/-- The place of a position is over its family. -/
theorem family_transportPlace (i : Fin (n + 1)) :
    TransportNode.family (transportPlace x i) = x.obj i := by
  rcases transportPlace_spec x i with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h | h | h⟩
  all_goals first | (rw [h, e]; rfl) | (rw [h.1, e]; rfl)

/-- Of the places of the module colour only the colour itself lies before other places. -/
theorem TransportNode.eq_of_isModule_le {a b : TransportNode.{u}} (ha : a.IsModule)
    (h : a ≤ b) : a = none ∨ a = b := by
  rcases a with _ | s
  · exact Or.inl rfl
  rcases b with _ | t
  · exact absurd h (WithBot.not_coe_le_bot s)
  cases s <;> cases t <;>
    first
      | exact Or.inr rfl
      | exact absurd rfl ha.1
      | exact absurd rfl ha.2.1
      | exact absurd rfl ha.2.2
      | exact absurd (WithBot.coe_le_coe.1 h) (by decide)

/-- Only the pair lies before an end of the module colour, apart from the colour itself. -/
theorem TransportNode.eq_pair_of_le_isModule {a b : TransportNode.{u}} (ha : ¬ a.IsModule)
    (hb : b.IsModule) (h : a ≤ b) :
    a = some .pair ∧ (b = some .projected ∨ b = some .acted) := by
  rcases a with _ | s
  · exact absurd isModule_none ha
  rcases b with _ | t
  · exact absurd h (WithBot.not_coe_le_bot s)
  cases s <;> cases t <;>
    first
      | exact ⟨rfl, Or.inl rfl⟩
      | exact ⟨rfl, Or.inr rfl⟩
      | exact absurd rfl hb.1
      | exact absurd rfl hb.2.1
      | exact absurd rfl hb.2.2
      | exact absurd isModule_projected ha
      | exact absurd isModule_acted ha
      | exact absurd (WithBot.coe_le_coe.1 h) (by decide)

namespace StandardFamily

/-- A composite to the module colour kills the algebra point when its first arrow into a module
colour does. -/
theorem kills_comp_module {X Y Z : StandardFamily.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (hY : Y = module)
    (hZ : Z = module) : Kills (f ≫ g) ↔ Kills f := by
  subst hY hZ
  rw [hom_ext_of_isWithoutAlgebra isWithoutAlgebra_module g (𝟙 _), Category.comp_id]

/-- An arrow between pairs that keeps the algebra point may be left out. -/
theorem kills_pair_comp {X Y Z : StandardFamily.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (hX : X = pair)
    (hY : Y = pair) (hf : KeepsAlgebra f) : Kills (f ≫ g) ↔ Kills g := by
  subst hX hY
  rw [hf.hom_ext (keepsAlgebra_id _), Category.id_comp]

end StandardFamily

variable {x}

section Free

variable (hx : IsFree (fun X : StandardFamily.{u} => IsWithoutAlgebra X) x)
  (hlast : x.obj (Fin.last n) ≠ StandardFamily.empty)
include hx

/-- In a free chain the arrows between families with algebra points keep them. -/
theorem keepsAlgebra_map {i j : Fin (n + 1)} (h : i ≤ j) (hi : ¬ IsWithoutAlgebra (x.obj i))
    (hj : ¬ IsWithoutAlgebra (x.obj j)) : KeepsAlgebra (x.map (homOfLE h)) :=
  not_not.1 fun hk => hx i j h hi hj ((StandardFamily.isNull_iff hi hj _).2 hk)

/-- In a free chain no family without algebra points lies between two with algebra points. -/
theorem not_between {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k)
    (hi : ¬ IsWithoutAlgebra (x.obj i)) (hj : IsWithoutAlgebra (x.obj j))
    (hk : ¬ IsWithoutAlgebra (x.obj k)) : False :=
  hx i k (h.trans h') hi hk ⟨x.obj j, x.map (homOfLE h), x.map (homOfLE h'), hj,
    (x.map_comp _ _).symm⟩

include hlast

/-- In a free chain not ending in the empty family this family follows no algebra point. -/
theorem not_before_empty {i j : Fin (n + 1)} (h : i ≤ j) (hi : ¬ IsWithoutAlgebra (x.obj i))
    (hj : x.obj j = StandardFamily.empty) : False := by
  have hl := Fin.le_last j
  have hje : IsWithoutAlgebra (x.obj j) := hj.symm ▸ StandardFamily.isWithoutAlgebra_empty
  rcases eq_cases (x.obj (Fin.last n)) with e | e | e | e
  · exact hlast e
  · exact not_between hx h hl hi hje (e.symm ▸ StandardFamily.not_isWithoutAlgebra_algebra)
  · exact StandardFamily.isEmpty_hom_empty_module.false
      (eqToHom hj.symm ≫ x.map (homOfLE hl) ≫ eqToHom e)
  · exact not_between hx h hl hi hje (e.symm ▸ StandardFamily.not_isWithoutAlgebra_pair)

/-- Along a free chain not ending in the empty family the places follow, with the arrows. -/
theorem map_transportPlace {i j : Fin (n + 1)} (h : i ≤ j) :
    ∃ hle : transportPlace x i ≤ transportPlace x j,
      HEq (TransportNode.hom _ _ hle) (x.map (homOfLE h)) := by
  have hsrc : ∀ {X Y : StandardFamily.{u}} (f : X ⟶ Y) {a b : TransportNode.{u}} (hab : a ≤ b),
      TransportNode.family a = X → TransportNode.family b = Y → IsWithoutAlgebra X →
        HEq (TransportNode.hom a b hab) f := by
    rintro _ _ f a b hab rfl rfl hX
    exact heq_of_eq (StandardFamily.hom_ext_of_isWithoutAlgebra hX _ _)
  have hkeep : ∀ {X Y : StandardFamily.{u}} (f : X ⟶ Y) {a b : TransportNode.{u}} (hab : a ≤ b),
      TransportNode.family a = X → TransportNode.family b = Y → ¬ IsWithoutAlgebra X →
        ¬ IsWithoutAlgebra Y → KeepsAlgebra f → HEq (TransportNode.hom a b hab) f := by
    rintro _ _ f a b hab rfl rfl hX hY hf
    exact heq_of_eq ((TransportNode.keepsAlgebra_hom hab hX hY).hom_ext hf)
  have hfi := family_transportPlace x i
  have hfj := family_transportPlace x j
  rcases transportPlace_spec x i with ⟨ei, hi⟩ | ⟨ei, hi⟩ | ⟨ei, hi⟩ | ⟨ei, hi⟩
  · have hXi : ¬ IsWithoutAlgebra (x.obj i) := ei.symm ▸ StandardFamily.not_isWithoutAlgebra_pair
    rcases transportPlace_spec x j with ⟨ej, hj⟩ | ⟨ej, hj⟩ | ⟨ej, -⟩ | ⟨ej, hj⟩
    · have hle : transportPlace x i ≤ transportPlace x j := le_of_eq (hi.trans hj.symm)
      exact ⟨hle, hkeep _ hle hfi hfj hXi (ej.symm ▸ StandardFamily.not_isWithoutAlgebra_pair)
        (keepsAlgebra_map hx h hXi (ej.symm ▸ StandardFamily.not_isWithoutAlgebra_pair))⟩
    · have hle : transportPlace x i ≤ transportPlace x j := by
        rw [hi, hj]
        exact WithBot.coe_le_coe.2 (Or.inr (Or.inl ⟨rfl, by decide⟩))
      exact ⟨hle, hkeep _ hle hfi hfj hXi (ej.symm ▸ StandardFamily.not_isWithoutAlgebra_algebra)
        (keepsAlgebra_map hx h hXi (ej.symm ▸ StandardFamily.not_isWithoutAlgebra_algebra))⟩
    · exact (not_before_empty hx hlast h hXi ej).elim
    · have key : ∀ {X Y : StandardFamily.{u}} (f : X ⟶ Y) (a b : TransportNode.{u}),
          a = some .pair → (b = some .projected ∧ StandardFamily.Kills f ∨
            b = some .acted ∧ ¬ StandardFamily.Kills f) → X = StandardFamily.pair →
            Y = StandardFamily.module → ∃ hab : a ≤ b, HEq (TransportNode.hom a b hab) f := by
        rintro _ _ f _ _ rfl hb rfl rfl
        have h₁ : (WithBot.some TransportSlot.pair : TransportNode.{u}) ≤ WithBot.some .projected :=
          WithBot.coe_le_coe.2 (Or.inr (Or.inl ⟨rfl, by decide⟩))
        have h₂ : (WithBot.some TransportSlot.pair : TransportNode.{u}) ≤ WithBot.some .acted :=
          WithBot.coe_le_coe.2 (Or.inr (Or.inl ⟨rfl, by decide⟩))
        obtain ⟨k₁, k₂⟩ := TransportNode.kills_hom h₁ h₂
        rcases hb with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
        · exact ⟨h₁, heq_of_eq (StandardFamily.hom_ext_of_kills (iff_of_true k₁ hf))⟩
        · exact ⟨h₂, heq_of_eq (StandardFamily.hom_ext_of_kills (iff_of_false k₂ hf))⟩
      refine key _ _ _ hi ?_ ei ej
      rcases hj with ⟨-, hnone⟩ | ⟨hj, k, hkj, hk, hkill⟩ | ⟨hj, -, hact⟩
      · exact absurd ei (hnone i h)
      · refine Or.inl ⟨hj, ?_⟩
        have hXk : ¬ IsWithoutAlgebra (x.obj k) :=
          hk.symm ▸ StandardFamily.not_isWithoutAlgebra_pair
        rcases le_total k i with hki | hik
        · exact (StandardFamily.kills_pair_comp (x.map (homOfLE hki)) (x.map (homOfLE h)) hk ei
            (keepsAlgebra_map hx hki hXk hXi)).1 (x.map_comp _ _ ▸ hkill)
        · rw [show homOfLE h = homOfLE hik ≫ homOfLE hkj from Subsingleton.elim _ _, x.map_comp]
          exact (StandardFamily.kills_pair_comp (x.map (homOfLE hik)) (x.map (homOfLE hkj)) ei hk
            (keepsAlgebra_map hx hik hXi hXk)).2 hkill
      · exact Or.inr ⟨hj, hact i h ei⟩
  · have hXi : ¬ IsWithoutAlgebra (x.obj i) :=
      ei.symm ▸ StandardFamily.not_isWithoutAlgebra_algebra
    rcases transportPlace_spec x j with ⟨ej, -⟩ | ⟨ej, hj⟩ | ⟨ej, -⟩ | ⟨ej, -⟩
    · exact StandardFamily.isEmpty_hom_algebra_pair.elim
        (eqToHom ei.symm ≫ x.map (homOfLE h) ≫ eqToHom ej)
    · have hle : transportPlace x i ≤ transportPlace x j := le_of_eq (hi.trans hj.symm)
      exact ⟨hle, hkeep _ hle hfi hfj hXi (ej.symm ▸ StandardFamily.not_isWithoutAlgebra_algebra)
        (keepsAlgebra_map hx h hXi (ej.symm ▸ StandardFamily.not_isWithoutAlgebra_algebra))⟩
    · exact (not_before_empty hx hlast h hXi ej).elim
    · exact StandardFamily.isEmpty_hom_algebra_module.elim
        (eqToHom ei.symm ≫ x.map (homOfLE h) ≫ eqToHom ej)
  · have hXi : IsWithoutAlgebra (x.obj i) := ei.symm ▸ StandardFamily.isWithoutAlgebra_empty
    rcases transportPlace_spec x j with ⟨ej, -⟩ | ⟨ej, hj⟩ | ⟨ej, hj⟩ | ⟨ej, -⟩
    · exact StandardFamily.isEmpty_hom_empty_pair.elim
        (eqToHom ei.symm ≫ x.map (homOfLE h) ≫ eqToHom ej)
    · have hle : transportPlace x i ≤ transportPlace x j := by
        rw [hi, hj]
        exact WithBot.coe_le_coe.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact ⟨hle, hsrc _ hle hfi hfj hXi⟩
    · have hle : transportPlace x i ≤ transportPlace x j := le_of_eq (hi.trans hj.symm)
      exact ⟨hle, hsrc _ hle hfi hfj hXi⟩
    · exact StandardFamily.isEmpty_hom_empty_module.elim
        (eqToHom ei.symm ≫ x.map (homOfLE h) ≫ eqToHom ej)
  · have hXi : IsWithoutAlgebra (x.obj i) := ei.symm ▸ StandardFamily.isWithoutAlgebra_module
    suffices hle : transportPlace x i ≤ transportPlace x j from ⟨hle, hsrc _ hle hfi hfj hXi⟩
    have hafter : ∀ k ≤ i, x.obj k = StandardFamily.pair → x.obj j = StandardFamily.module :=
      fun k hki hk => by
        have hXk : ¬ IsWithoutAlgebra (x.obj k) :=
          hk.symm ▸ StandardFamily.not_isWithoutAlgebra_pair
        rcases eq_cases (x.obj j) with e | e | e | e
        · exact (not_before_empty hx hlast (hki.trans h) hXk e).elim
        · exact (not_between hx hki h hXk hXi
            (e.symm ▸ StandardFamily.not_isWithoutAlgebra_algebra)).elim
        · exact e
        · exact (not_between hx hki h hXk hXi
            (e.symm ▸ StandardFamily.not_isWithoutAlgebra_pair)).elim
    have hcomp : ∀ (k : Fin (n + 1)) (hki : k ≤ i), x.obj j = StandardFamily.module →
        (StandardFamily.Kills (x.map (homOfLE (hki.trans h))) ↔
          StandardFamily.Kills (x.map (homOfLE hki))) := fun k hki ej => by
      rw [show homOfLE (hki.trans h) = homOfLE hki ≫ homOfLE h from Subsingleton.elim _ _,
        x.map_comp]
      exact StandardFamily.kills_comp_module _ _ ei ej
    have hXpair : ¬ IsWithoutAlgebra StandardFamily.pair.{u} :=
      StandardFamily.not_isWithoutAlgebra_pair
    rcases hi with ⟨hi, -⟩ | ⟨hi, k, hki, hk, hkill⟩ | ⟨hi, ⟨k, hki, hk⟩, hact⟩
    · rw [hi]
      exact bot_le
    all_goals
      have ej := hafter k hki hk
      rcases transportPlace_spec x j with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, hj⟩
      · exact absurd (ej.symm.trans e) StandardFamily.ne_of_cases.2.2.2.2.2
      · exact absurd (e.symm.trans ej) StandardFamily.ne_of_cases.2.2.2.1
      · exact absurd (e.symm.trans ej) StandardFamily.ne_of_cases.2.1
      rcases hj with ⟨-, hnone⟩ | ⟨hj, k', hk'j, hk', hkill'⟩ | ⟨hj, -, hact'⟩
      · exact absurd hk (hnone k (hki.trans h))
    · exact le_of_eq (hi.trans hj.symm)
    · exact absurd ((hcomp k hki ej).2 hkill) (hact' k (hki.trans h) hk)
    · exfalso
      have hXk : ¬ IsWithoutAlgebra (x.obj k) := hk.symm ▸ hXpair
      have hXk' : ¬ IsWithoutAlgebra (x.obj k') := hk'.symm ▸ hXpair
      rcases le_total k' k with hle | hle
      · refine hact k hki hk ((hcomp k hki ej).1 ?_)
        exact (StandardFamily.kills_pair_comp (x.map (homOfLE hle))
          (x.map (homOfLE (hki.trans h))) hk' hk (keepsAlgebra_map hx hle hXk' hXk)).1
            (x.map_comp _ _ ▸ hkill')
      · refine hact k hki hk ((hcomp k hki ej).1 ?_)
        rw [show homOfLE (hki.trans h) = homOfLE hle ≫ homOfLE hk'j from Subsingleton.elim _ _,
          x.map_comp]
        exact (StandardFamily.kills_pair_comp (x.map (homOfLE hle)) (x.map (homOfLE hk'j)) hk hk'
          (keepsAlgebra_map hx hle hXk hXk')).2 hkill'
    · exact le_of_eq (hi.trans hj.symm)

/-- **A free chain not ending in the empty family has the shape of an action.** -/
theorem mem_range_transportNerve :
    x ∈ (Subcomplex.range transportNerve.{u}).obj (op ⦋n⦌) := by
  choose hle hmap using fun {i j : Fin (n + 1)} (h : i ≤ j) => map_transportPlace hx hlast h
  refine ⟨Monotone.functor (f := transportPlace x) fun i j h => hle h, ?_⟩
  exact CategoryTheory.Functor.hext (family_transportPlace x) fun i j f =>
    (hmap (leOfHom f)).trans (heq_of_eq (congrArg x.map (Subsingleton.elim _ _)))

end Free

/-- **A chain has one lift to the shape of an action unless it lies at the module colour.** -/
theorem eq_or_isModule_of_transportNerve_eq {s s' : ComposableArrows TransportNode.{u} n}
    (h : transportNerve.app (op ⦋n⦌) s = transportNerve.app (op ⦋n⦌) s') :
    s = s' ∨ (∀ i, (s.obj i).IsModule) ∧ ∀ i, (s'.obj i).IsModule := by
  have hobj : ∀ i, TransportNode.family (s.obj i) = TransportNode.family (s'.obj i) :=
    fun i => Functor.congr_obj h i
  by_cases hall : ∀ i, (s.obj i).IsModule
  · exact Or.inr ⟨hall, fun i => (TransportNode.isModule_iff _).2
      ((hobj i).symm.trans ((TransportNode.isModule_iff _).1 (hall i)))⟩
  obtain ⟨j, hj⟩ := not_forall.1 hall
  have hj' : s.obj j = s'.obj j :=
    (TransportNode.eq_or_isModule_of_family_eq (hobj j)).resolve_right fun h' => hj h'.1
  have hpt : ∀ i, s.obj i = s'.obj i := fun i => by
    rcases TransportNode.eq_or_isModule_of_family_eq (hobj i) with e | ⟨hi, hi'⟩
    · exact e
    rcases le_total i j with hij | hji
    · have a := (TransportNode.eq_of_isModule_le hi (leOfHom (s.map (homOfLE hij)))).resolve_right
        fun e => hj (e ▸ hi)
      have b := (TransportNode.eq_of_isModule_le hi' (leOfHom (s'.map (homOfLE hij)))).resolve_right
        fun e => hj (hj' ▸ e ▸ hi')
      exact a.trans b.symm
    · have key : ∀ {p r r' : TransportNode.{u}}, ¬ p.IsModule → r.IsModule → r'.IsModule →
          ∀ (a : p ≤ r) (a' : p ≤ r'), HEq (TransportNode.hom p r a) (TransportNode.hom p r' a') →
            r = r' := by
        intro p r r' hp hr hr' a a' e
        obtain ⟨rfl, rfl | rfl⟩ := TransportNode.eq_pair_of_le_isModule hp hr a <;>
          obtain ⟨-, rfl | rfl⟩ := TransportNode.eq_pair_of_le_isModule hp hr' a'
        · rfl
        · obtain ⟨k₁, k₂⟩ := TransportNode.kills_hom a a'
          exact absurd (eq_of_heq e ▸ k₁) k₂
        · obtain ⟨k₁, k₂⟩ := TransportNode.kills_hom a' a
          exact absurd ((eq_of_heq e).symm ▸ k₁) k₂
        · rfl
      refine key hj hi hi' (leOfHom (s.map (homOfLE hji)))
        (hj'.symm ▸ leOfHom (s'.map (homOfLE hji))) ?_
      have e : HEq ((s ⋙ TransportNode.toStandard).map (homOfLE hji))
          ((s' ⋙ TransportNode.toStandard).map (homOfLE hji)) :=
        congr_arg_heq (fun F => F.map (homOfLE hji)) h
      have hrw : ∀ {p p' : TransportNode.{u}} (_ : p = p') {r : TransportNode.{u}} (a : p ≤ r)
          (a' : p' ≤ r), HEq (TransportNode.hom p r a) (TransportNode.hom p' r a') := by
        rintro p _ rfl r a a'
        rfl
      exact e.trans (hrw hj'.symm _ _)
  exact Or.inl (CategoryTheory.Functor.ext hpt fun _ _ _ => Subsingleton.elim _ _)

end FieldTheoryResults.DefectTriple

end
