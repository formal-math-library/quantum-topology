/-
Cocartesian lifts in displayed categories and conditions on strings that are local.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cells

/-!
# Cocartesian lifts and local conditions

A displayed category over a preorder `P` is the collage of a diagram of functors when its objects
move along `i ≤ j` by cocartesian morphisms. Strings of length `n + 1` are then, up to a unique
isomorphism, a string of length `n` and an edge that starts where it ends.

## Main definitions

* `FurtherProofs.CatC.Displayed.IsPush`, `HasPushes`: cocartesian morphisms over `P`.
* `FurtherProofs.CatC.Condition.IsLocal`: conditions that may be checked on a front part and the
  last edge of a string.
-/

open CategoryTheory HigherCat Simplicial

namespace FurtherProofs.CatC

namespace Displayed

variable {m m' : SegalGamma} {P Q : Type} [Preorder P] [Preorder Q] (W : Displayed m P)

/-- A morphism over `i ≤ j` and an identity is cocartesian: morphisms out of its source over
`i ≤ l`, for `j ≤ l`, factor uniquely through it. -/
def IsPush {i j : P} {h : i ≤ j} {k : SegalGamma} {r : m ⟶ k} {x : W.Ob i r} {y : W.Ob j r}
    (a : W.Hom h (𝟙 k) x y) : Prop :=
  ∀ {l : P} (h' : j ≤ l) {k' : SegalGamma} (g : k ⟶ k') (z : W.Ob l (r ≫ g)),
    Function.Bijective fun b : W.Hom h' g y z => (W.comp a b : W.Hom (h.trans h') g x z)

/-- Every object moves along every inequality by a cocartesian morphism. -/
def HasPushes : Prop :=
  ∀ {i j : P} (h : i ≤ j) {k : SegalGamma} {r : m ⟶ k} (x : W.Ob i r),
    ∃ (y : W.Ob j r) (a : W.Hom h (𝟙 k) x y), W.IsPush a

variable {W}

theorem IsPush.restrict {i j : Q} {h : i ≤ j} (f : m ⟶ m') (t : Q →o P) {k : SegalGamma}
    {r : m' ⟶ k} {x : W.Ob (t i) (f ≫ r)} {y : W.Ob (t j) (f ≫ r)}
    {a : W.Hom (t.monotone h) (𝟙 k) x y} (ha : W.IsPush a) :
    (W.restrict f t).IsPush (i := i) (j := j) (h := h) (r := r) (x := x) (y := y) a :=
  fun h' _ g z => ha (t.monotone h') g z

theorem HasPushes.restrict (hW : W.HasPushes) (f : m ⟶ m') (t : Q →o P) :
    (W.restrict f t).HasPushes := fun h k r x => by
  obtain ⟨y, a, ha⟩ := hW (t.monotone h) (r := f ≫ r) x
  exact ⟨y, a, ha.restrict f t⟩

theorem Map.map_heq {W W' : Displayed m P} {F G : Map W W'} (h : F = G) {i j : P} {h' : i ≤ j}
    {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r} {y : W.Ob j (r ≫ g)}
    (a : W.Hom h' g x y) : HEq (F.map a) (G.map a) := by
  subst h
  rfl

theorem obj_surjective {W W' : Displayed m P} (e : W ≅ W') {i : P} {k : SegalGamma} {r : m ⟶ k} :
    Function.Surjective (e.hom.obj (i := i) (r := r)) :=
  fun x => ⟨e.inv.obj x, congrArg (fun F : Map W' W' => F.obj x) e.inv_hom_id⟩

/-- An isomorphism is bijective on morphisms. -/
theorem map_bijective {W W' : Displayed m P} (e : W ≅ W') {i j : P} {h : i ≤ j}
    {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r} {y : W.Ob j (r ≫ g)} :
    Function.Bijective (e.hom.map (h := h) (g := g) (x := x) (y := y)) := by
  have hi : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : W.Ob i r), e.inv.obj (e.hom.obj x) = x :=
    fun x => congrArg (fun F : Map W W => F.obj x) e.hom_inv_id
  refine ⟨fun a a' ha => eq_of_heq ?_, fun b => ?_⟩
  · exact (Map.map_heq e.hom_inv_id a).symm.trans
      ((heq_of_eq (congrArg e.inv.map ha)).trans (Map.map_heq e.hom_inv_id a'))
  · have key : ∀ (x' : W.Ob i r) (y' : W.Ob j (r ≫ g)) (hx : x' = x) (hy : y' = y)
        (a : W.Hom h g x' y'), HEq (e.hom.map a) b → ∃ a : W.Hom h g x y, e.hom.map a = b := by
      rintro _ _ rfl rfl a ha
      exact ⟨a, eq_of_heq ha⟩
    exact key _ _ (hi x) (hi y) (e.inv.map b) (Map.map_heq e.inv_hom_id b)

/-- Cocartesian morphisms pass along isomorphisms. -/
theorem HasPushes.of_iso {W W' : Displayed m P} (e : W ≅ W') (hW : W.HasPushes) :
    W'.HasPushes := fun h k r x => by
  obtain ⟨x, rfl⟩ := obj_surjective e x
  obtain ⟨y, a, ha⟩ := hW h x
  refine ⟨e.hom.obj y, e.hom.map a, fun {l} h' {k'} g z => ?_⟩
  obtain ⟨z, rfl⟩ := obj_surjective e z
  exact (Function.Bijective.of_comp_iff _ (map_bijective e (x := y) (y := z))).1
    ((congrArg Function.Bijective (funext fun b => (e.hom.map_comp a b).symm)).mpr
      ((map_bijective e).comp (ha h' g z)))

end Displayed

open Displayed

/-- A condition on strings is local when objects of the displayed categories with it move by
cocartesian morphisms, when it passes along isomorphisms that are the identity on the vertices, and
when it may be checked on the front part and the last edge. -/
structure Condition.IsLocal (C : Condition) : Prop where
  /-- Objects move by cocartesian morphisms. -/
  hasPushes : ∀ {m : SegalGamma} {P : Type} [Preorder P] {W : Displayed m P},
    C.prop W → W.HasPushes
  /-- The condition passes along isomorphisms that are the identity on the vertices. -/
  of_iso : ∀ {m : SegalGamma} {P : Type} [Preorder P] {W W' : Displayed m P} (e : W ≅ W'),
    IsVertical e.hom → C.prop W → C.prop W'
  /-- The condition may be checked on the front part and the last edge. -/
  glue : ∀ {m : SegalGamma} {n : ℕ} {W : Displayed m (Fin (n + 1 + 1))}, W.HasPushes →
    C.prop (W.restrict (𝟙 m) (Canon.SimplicialSpace.frontIncl n 1).toOrderHom) →
    C.prop (W.restrict (𝟙 m) (Canon.SimplicialSpace.backIncl n 1).toOrderHom) → C.prop W

/-- A condition on edges: it passes to restrictions, to isomorphic edges and to composites. -/
structure EdgeCondition where
  /-- The condition. -/
  prop : ∀ {m : SegalGamma}, Displayed m (Fin 2) → Prop
  /-- It passes to restrictions. -/
  restrict : ∀ {m m' : SegalGamma} {W : Displayed m (Fin 2)} (f : m ⟶ m') (t : Fin 2 →o Fin 2),
    prop W → prop (W.restrict f t)
  /-- It passes along isomorphisms that are the identity on the vertices. -/
  of_iso : ∀ {m : SegalGamma} {W W' : Displayed m (Fin 2)} (e : W ≅ W'), IsVertical e.hom →
    prop W → prop W'
  /-- It passes to composites. -/
  comp : ∀ {m : SegalGamma} {W : Displayed m (Fin 3)}, W.HasPushes →
    prop (W.restrict (𝟙 m) (SimplexCategory.δ (2 : Fin 3)).toOrderHom) →
    prop (W.restrict (𝟙 m) (SimplexCategory.δ (0 : Fin 3)).toOrderHom) →
    prop (W.restrict (𝟙 m) (SimplexCategory.δ (1 : Fin 3)).toOrderHom)

/-- The strings all of whose edges satisfy a condition. -/
def EdgeCondition.toCondition (E : EdgeCondition) : Condition where
  prop W := W.HasPushes ∧ ∀ t, E.prop (W.restrict (𝟙 _) t)
  restrict f t h := ⟨HasPushes.restrict h.1 f t, fun s => E.restrict f OrderHom.id (h.2 (t.comp s))⟩

theorem EdgeCondition.isLocal_toCondition (E : EdgeCondition) : E.toCondition.IsLocal where
  hasPushes h := h.1
  of_iso e he h := ⟨HasPushes.of_iso e h.1, fun t => E.of_iso ((restrictFunctor (𝟙 _) t).mapIso e)
    (he.restrict (𝟙 _) t) (h.2 t)⟩
  glue {m n W} hW hf hb := by
    have key : ∀ {t t' : Fin 2 →o Fin (n + 1 + 1)}, E.prop (W.restrict (𝟙 m) t) →
        t 0 = t' 0 → t 1 = t' 1 → E.prop (W.restrict (𝟙 m) t') := fun {t t'} h h₀ h₁ => by
      obtain rfl : t = t' := OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))
      exact h
    have hf' (u : Fin 2 →o Fin (n + 1)) : E.prop (W.restrict (𝟙 m)
        ((Canon.SimplicialSpace.frontIncl n 1).toOrderHom.comp u)) := hf.2 u
    have hb' (u : Fin 2 →o Fin 2) : E.prop (W.restrict (𝟙 m)
        ((Canon.SimplicialSpace.backIncl n 1).toOrderHom.comp u)) := hb.2 u
    refine ⟨hW, fun t => ?_⟩
    have ht : (t 0 : ℕ) ≤ t 1 := t.monotone (Fin.zero_le 1)
    have hl : (t 1 : ℕ) ≤ n + 1 := Nat.le_of_lt_succ (t 1).2
    by_cases h₁ : (t 1 : ℕ) ≤ n
    · exact key (hf' ⟨![⟨t 0, ht.trans_lt (Nat.lt_succ_of_le h₁)⟩, ⟨t 1, Nat.lt_succ_of_le h₁⟩],
        Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 ht)⟩) (Fin.ext rfl) (Fin.ext rfl)
    by_cases h₀ : n ≤ (t 0 : ℕ)
    · exact key (hb' ⟨![⟨t 0 - n, by omega⟩, ⟨t 1 - n, by omega⟩],
          Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 (Nat.sub_le_sub_right ht n))⟩)
        (Fin.ext (Nat.add_sub_cancel' h₀)) (Fin.ext (Nat.add_sub_cancel' (h₀.trans ht)))
    let s : Fin 3 →o Fin (n + 1 + 1) := ⟨![t 0, ⟨n, by omega⟩, t 1],
      Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨(not_le.1 h₀).le, (not_le.1 h₁).le⟩)⟩
    refine key (t := s.comp (SimplexCategory.δ (1 : Fin 3)).toOrderHom)
      (E.comp (W := W.restrict (𝟙 m) s) (HasPushes.restrict hW _ s) ?_ ?_) rfl rfl
    · exact key (t' := s.comp (SimplexCategory.δ (2 : Fin 3)).toOrderHom)
        (hf' ⟨![⟨t 0, (not_le.1 h₀).trans (Nat.lt_succ_self n)⟩, Fin.last n],
          Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 (not_le.1 h₀).le)⟩)
        (Fin.ext rfl) (Fin.ext rfl)
    · exact key (t' := s.comp (SimplexCategory.δ (0 : Fin 3)).toOrderHom) (hb' OrderHom.id)
        (Fin.ext rfl) (Fin.ext (show n + 1 = (t 1 : ℕ) by omega))

end FurtherProofs.CatC
