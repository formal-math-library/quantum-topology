import Canon.InfinityCat.FinPointedSmash
import Canon.Lemmas.Checks.PointedMorita.LineFaces

/-!
# Families of open subsets of several copies of a space

A factorization algebra on `r` copies of a space `Y` has values on the open subsets of `Y` for every
map from the set of copies to a finite set: the value at `U ⊆ Y` and at a point `a` of this finite
set is the value at the copies of `U` that go to `a`.

## Main definitions and results

* `FactorizationHomology.sheets`: the functor that sends a map from the set of copies and a family
  of open subsets of `Y` to the family of these copies.
* `FactorizationHomology.sheet`: the copies that a map to the one-point set keeps.
-/

universe u

open CategoryTheory TopologicalSpace InfinityCat

namespace FactorizationHomology

/-- The smash product of two maps at a pair of points. -/
theorem smash_map_eq_some_iff {a b c d : ℕ} (f : FinPtd.of.{u} a ⟶ FinPtd.of b)
    (g : FinPtd.of.{u} c ⟶ FinPtd.of d) (i : Fin (a * c)) (j : Fin (b * d)) :
    (FinPtd.smash.{u}.map (X := (FinPtd.of a, FinPtd.of c)) (Y := (FinPtd.of b, FinPtd.of d))
        (f, g) : Fin (a * c) → Option (Fin (b * d))) i = some j ↔
      f (finProdFinEquiv.symm i).1 = some (finProdFinEquiv.symm j).1 ∧
        g (finProdFinEquiv.symm i).2 = some (finProdFinEquiv.symm j).2 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Equiv.symm_apply_apply]
  change ((f _).bind fun x => (g _).map fun y => finProdFinEquiv (x, y)) = _ ↔ _
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, _, h', rfl, rfl⟩
    exact ⟨h, h'⟩
  · exact fun h => ⟨x, h.1, y, h.2, rfl, rfl⟩

variable {Y : Type u} [TopologicalSpace Y] {r : ℕ}

/-- The copies of `U` that `φ` sends to `a`. -/
def sheetsOpen {k : ℕ} (φ : Fin r → Option (Fin k)) (a : Fin k) (U : Opens Y) :
    Opens (Fin r × Y) where
  carrier := {x | φ x.1 = some a ∧ x.2 ∈ U}
  is_open' := ((isOpen_discrete {j | φ j = some a}).preimage continuous_fst).inter
    (U.isOpen.preimage continuous_snd)

/-- The functor that sends a map `φ` from the set of copies and a family of open subsets of `Y` to
the family of their copies, joined along `φ`. -/
def sheets (Y : Type u) [TopologicalSpace Y] (r : ℕ) :
    Under (FinPtd.of.{u} r) × OpenFam Y ⥤ OpenFam (Fin r × Y) where
  obj x := ⟨x.1.right.card * x.2.card, fun i =>
    sheetsOpen x.1.hom (finProdFinEquiv.symm i).1 (x.2.mem (finProdFinEquiv.symm i).2)⟩
  map {x y} f := ⟨FinPtd.smash.map (X := (x.1.right, FinPtd.of x.2.card))
    (Y := (y.1.right, FinPtd.of y.2.card)) (f.1.right, f.2.1), by
      refine ⟨fun i j h => ?_, fun i i' j h h' hne => Set.disjoint_left.2 fun p hp hp' => ?_⟩
      · obtain ⟨h₁, h₂⟩ := (smash_map_eq_some_iff _ _ _ _).1 h
        refine fun p hp => ⟨?_, f.2.2.1 _ _ h₂ hp.2⟩
        rw [← Under.w f.1]
        exact (congrArg (Option.bind · f.1.right) hp.1).trans h₁
      · have h₁ := Option.some_injective _ (hp.1.symm.trans hp'.1)
        refine Set.disjoint_left.1 (f.2.2.2 _ _ _ ((smash_map_eq_some_iff _ _ _ _).1 h).2
          ((smash_map_eq_some_iff _ _ _ _).1 h').2 fun h₂ => hne ?_) hp.2 hp'.2
        exact finProdFinEquiv.symm.injective (Prod.ext h₁ h₂)⟩
  map_id x := Subtype.ext (FinPtd.smash.map_id (x.1.right, FinPtd.of x.2.card))
  map_comp {x y z} f g := Subtype.ext (FinPtd.smash.map_comp (X := (x.1.right, FinPtd.of x.2.card))
    (Y := (y.1.right, FinPtd.of y.2.card)) (Z := (z.1.right, FinPtd.of z.2.card))
    (f.1.right, f.2.1) (g.1.right, g.2.1))

/-- If the members of a family are the unions of the members that a morphism sends to them, so are
their copies. -/
theorem exists_mem_sheets {x y : Under (FinPtd.of.{u} r) × OpenFam Y} (f : x ⟶ y)
    (hf : ∀ b, ∀ p ∈ y.2.mem b, ∃ a, f.2.1 a = some b ∧ p ∈ x.2.mem a) :
    ∀ b, ∀ p ∈ ((sheets Y r).obj y).mem b,
      ∃ a, ((sheets Y r).map f).1 a = some b ∧ p ∈ ((sheets Y r).obj x).mem a := by
  rintro b p ⟨hp, hp'⟩
  obtain ⟨a₂, ha₂, hpa⟩ := hf _ _ hp'
  rw [← Under.w f.1] at hp
  obtain ⟨a₁, ha₁, h⟩ := Option.bind_eq_some_iff.1 hp
  refine ⟨finProdFinEquiv (a₁, a₂), (smash_map_eq_some_iff _ _ _ _).2 ?_, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply]
    exact ⟨h, ha₂⟩
  · rw [Equiv.symm_apply_apply]
    exact ha₁
  · rw [Equiv.symm_apply_apply]
    exact hpa

variable (Y) in
/-- The functor that sends a family of open subsets of `Y` to the copies that `ψ` does not
forget. -/
def sheet (ψ : FinPtd.of.{u} r ⟶ FinPtd.of 1) : OpenFam Y ⥤ OpenFam (Fin r × Y) :=
  OpenFam.mapOpens ⟨fun U => sheetsOpen ψ (0 : Fin 1) U, fun _ _ h _ hx => ⟨hx.1, h hx.2⟩⟩
    fun _ _ h => Set.disjoint_left.2 fun _ hx hx' => Set.disjoint_left.1 h hx.2 hx'.2

end FactorizationHomology
