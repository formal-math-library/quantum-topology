import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Monotone truth values as a target of field theories

For a set of entries, intervals `i ≤ j` of a first direction and an interval of a second, a truth
value that is monotone in the pair `i ≤ j`: these form, discretely in each level, a functor from
Segal's category to two-fold simplicial spaces with 1-morphisms that are not invertible.

## Main definitions

* `HigherBord.twoColourTarget`: this functor.
-/

open CategoryTheory Opposite Simplicial HigherCat

namespace HigherBord

variable {a b a' b' m m' : ℕ}

/-- Truth values for each set of entries, each pair of intervals `i ≤ j` of the first direction
and each interval of the second, monotone in the pair. -/
def TwoColourValues (m a b : ℕ) : Type :=
  {Φ : Set (Fin m) → ∀ i j : Fin (a + 1), i ≤ j → Fin (b + 1) → Prop //
    ∀ S i i' j j' (hij : i ≤ j) (hij' : i' ≤ j') u, i' ≤ i → j ≤ j' →
      Φ S i j hij u → Φ S i' j' hij' u}

/-- The truth values at selected intervals. -/
def TwoColourValues.reindex (g : Fin (a' + 1) →o Fin (a + 1)) (h : Fin (b' + 1) →o Fin (b + 1))
    (Φ : TwoColourValues m a b) : TwoColourValues m a' b' :=
  ⟨fun S i j hij u => Φ.1 S (g i) (g j) (g.monotone hij) (h u),
    fun S _ _ _ _ _ _ u hi hj => Φ.2 S _ _ _ _ _ _ (h u) (g.monotone hi) (g.monotone hj)⟩

/-- The truth values pushed forward along a map of pointed sets. -/
def TwoColourValues.gamma (f : Fin (m + 1) → Fin (m' + 1)) (Φ : TwoColourValues m a b) :
    TwoColourValues m' a b :=
  ⟨fun S => Φ.1 {β | ∃ β' ∈ S, f β.succ = β'.succ},
    fun S => Φ.2 {β | ∃ β' ∈ S, f β.succ = β'.succ}⟩

/-- The target: in each level the discrete space of the truth values. -/
noncomputable def twoColourTarget : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1) where
  obj m :=
    { obj := fun K => discrete.obj (TwoColourValues m (K.unop 0).len (K.unop 1).len)
      map := fun g => discrete.map (TypeCat.ofHom
        (TwoColourValues.reindex (g.unop 0).toOrderHom (g.unop 1).toOrderHom))
      map_id := fun K => discrete.map_id _
      map_comp := fun g g' => by
        rw [← discrete.map_comp]
        rfl }
  map f :=
    { app := fun K => discrete.map (TypeCat.ofHom (TwoColourValues.gamma f.hom.toFun))
      naturality := fun K K' g => by
        rw [← discrete.map_comp, ← discrete.map_comp]
        rfl }
  map_id m := by
    ext K L Φ : 6
    refine Subtype.ext (funext fun S => ?_)
    refine congrArg Φ.1 (Set.ext fun β => ?_)
    exact ⟨fun ⟨β', h, e⟩ => (Fin.succ_injective _ e) ▸ h, fun h => ⟨β, h, rfl⟩⟩
  map_comp {m m' m''} f g := by
    ext K L Φ : 6
    refine Subtype.ext (funext fun S => ?_)
    refine congrArg Φ.1 (Set.ext fun β => ?_)
    constructor
    · rintro ⟨β'', h, e⟩
      obtain ⟨β', e'⟩ : ∃ β' : Fin m', f.hom.toFun β.succ = β'.succ := by
        refine Fin.exists_succ_eq.2 (fun h0 => Fin.succ_ne_zero β'' ?_) |>.imp fun _ => Eq.symm
        rw [← e]
        exact (congrArg g.hom.toFun h0).trans g.hom.map_point
      exact ⟨β', ⟨β'', h, (congrArg g.hom.toFun e').symm.trans e⟩, e'⟩
    · rintro ⟨β', ⟨β'', h, e⟩, e'⟩
      exact ⟨β'', h, (congrArg g.hom.toFun e').trans e⟩

end HigherBord
