import Canon.Lemmas.ComplementaryLemmas.KilledLoop.Composition
import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# Marked maps and an arrow that kills a loop

The homotopy category of the infinity-category `X A` has a functor `marking A` to monoids: it sends
`0` and `1` to the multiplicative monoid of the integers, their arrow to the identity, and `2` to
the trivial monoid. Maps that carry the element zero of the monoid at `0` or at `1` to a unit are
hence all maps to `2` and no others.

## Main results

* `ComplementaryLemmas.KilledLoop.forall_isUnit_iff`: the description of these maps.
* `ComplementaryLemmas.KilledLoop.exists_fillers_marked`: for every end, there is an equivalence between
  the spaces of such maps that is composition with the arrow from `0` to `1` on every single
  simplex.
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory

namespace ComplementaryLemmas.KilledLoop

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- A vertex is the vertex of its object. -/
theorem eq_pt (x : (X A) _⦋0⦌) : x = pt A (Simplex.obj (n := 0) x 0) := by
  refine Simplex.ext (n := 0) (fun i => congrArg _ (Subsingleton.elim (α := Fin 1) i 0))
    fun {i j k} p q => ?_
  obtain rfl := Subsingleton.elim (α := Fin 1) i j
  exact Simplex.val_refl_left _ _

theorem vertex_ext {x y : (X A) _⦋0⦌} (h : Simplex.obj (n := 0) x 0 = Simplex.obj (n := 0) y 0) :
    x = y :=
  (eq_pt x).trans ((congrArg (pt A) h).trans (eq_pt y).symm)

variable (A) in
/-- The arrow from `0` to `1`, with its ends. -/
def arrowEdge : Edge (pt A 0) (pt A 1) :=
  .mk (arrow A) (eq_pt _) (eq_pt _)

section Marking

variable (A) in
/-- The functor from the homotopy category to the numbers `0 < 1 < 2`. -/
def objFunctor : ((truncation 2).obj (X A)).HomotopyCategory ⥤ Fin 3 :=
  Truncated.HomotopyCategory.lift (fun v => Simplex.obj (n := 0) v 0)
    (fun {x y} e => homOfLE (by
      obtain ⟨e, rfl, rfl⟩ := e
      exact (Simplex.obj (n := 1) e).monotone (Fin.zero_le 1)))
    (fun _ => rfl) (fun _ => rfl)

/-- The multiplicative monoid of the integers at `0` and at `1`, and the trivial monoid at `2`. -/
@[simps]
def monoids : Fin 3 ⥤ MonCat where
  obj a := .of (PLift (a ≠ 2) → ℤ)
  map {a b} f := MonCat.ofHom
    { toFun s h := s ⟨fun ha => h.down (le_antisymm (Fin.le_last b) (ha ▸ leOfHom f))⟩
      map_one' := rfl
      map_mul' _ _ := rfl }

variable (A) in
/-- The functor from the homotopy category to monoids. -/
noncomputable def marking : hoFunctor.obj (X A) ⥤ Mon (Type) :=
  objFunctor A ⋙ monoids ⋙ MonTypeEquivalenceMon.inverse

/-- The element zero of the monoid at a vertex. Maps carry it to the element zero. -/
def zero (x : (X A) _⦋0⦌) : 𝟙_ (Type) ⟶ ((marking A).obj (Truncated.HomotopyCategory.mk x)).X :=
  ↾fun _ => (0 : PLift (Simplex.obj (n := 0) x 0 ≠ 2) → ℤ)

attribute [local instance] ComonObj.instTensorUnit in
/-- The element zero is a unit exactly at `2`. -/
theorem isUnit_zero_iff {x : (X A) _⦋0⦌} :
    IsUnit (show Conv (𝟙_ (Type)) _ from zero x) ↔ x = pt A 2 := by
  constructor
  · rintro ⟨v, hv⟩
    have h := ConcreteCategory.congr_hom v.val_inv PUnit.unit
    rw [Conv.mul_eq, Conv.one_eq, hv] at h
    have h' : (0 : PLift (Simplex.obj (n := 0) x 0 ≠ 2) → ℤ) *
        (show PLift (Simplex.obj (n := 0) x 0 ≠ 2) → ℤ from
          ConcreteCategory.hom (show 𝟙_ (Type) ⟶ _ from v.inv) PUnit.unit) = 1 := h
    by_contra hx
    exact zero_ne_one ((zero_mul _).symm.trans (congrFun h'
      ⟨fun h₂ => hx ((eq_pt x).trans (congrArg (pt A) h₂))⟩))
  · rintro rfl
    have h : Subsingleton (PLift ((2 : Fin 3) ≠ 2) → ℤ) :=
      ⟨fun a b => funext fun h => absurd rfl h.down⟩
    have : Subsingleton (Conv (𝟙_ (Type))
        ((marking A).obj (Truncated.HomotopyCategory.mk (pt A 2))).X) :=
      ⟨fun a b => ConcreteCategory.hom_ext _ _ fun _ => h.elim _ _⟩
    exact isUnit_of_subsingleton _

end Marking

section Marked

variable {x z : (X A) _⦋0⦌}

attribute [local instance] ComonObj.instTensorUnit in
/-- All vertices of a simplex of maps carry zero to a unit exactly if the maps end at `2`. -/
theorem forall_isUnit_iff (g : (homL (X A) x z : SSet.{u}) _⦋n⦌) :
    (∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (f : Edge x z),
      f.edge = ((homL (X A) x z : SSet.{u}).map v.op g).1 →
        IsUnit (show Conv (𝟙_ (Type)) _ from
          zero x ≫ ((marking A).map (Truncated.HomotopyCategory.homMk f.toTruncated)).hom)) ↔
      z = pt A 2 := by
  refine ⟨fun h => ?_, fun hz _ _ _ => isUnit_zero_iff.2 hz⟩
  let e := (homL (X A) x z : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op g
  exact isUnit_zero_iff.1 (h (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) (.mk e.1
    ((vertex_ext (x := (X A).δ 1 e.1)
      (y := (X A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.1) rfl).trans e.2.1)
    (e.2.2.trans (vertex_ext rfl))) rfl)

theorem eq_top_of_iff {S : (homL (X A) x (pt A 2) : SSet.{u}).Subcomplex}
    (hS : ∀ (n : ℕ) (g : (homL (X A) x (pt A 2) : SSet.{u}) _⦋n⦌),
      g ∈ S.obj (op ⦋n⦌) ↔ pt A 2 = pt A 2) : S = ⊤ :=
  top_le_iff.1 fun ⟨n⟩ g _ => n.rec (motive := fun n => ∀ g, g ∈ S.obj (op n))
    (fun n g => (hS n g).2 rfl) g

theorem eq_bot_of_iff {S : (homL (X A) x z : SSet.{u}).Subcomplex}
    (hS : ∀ (n : ℕ) (g : (homL (X A) x z : SSet.{u}) _⦋n⦌), g ∈ S.obj (op ⦋n⦌) ↔ z = pt A 2)
    (hz : z ≠ pt A 2) : S = ⊥ :=
  le_bot_iff.1 fun ⟨n⟩ g => n.rec (motive := fun n => ∀ g, g ∈ S.obj (op n) → False)
    (fun n g hg => hz ((hS n g).1 hg)) g

/-- For subcomplexes of the maps to a vertex that are everything at `2` and empty elsewhere, there
is an equivalence that is composition with the arrow from `0` to `1` on every single simplex. -/
theorem exists_fillers_marked {S : (homL (X A) (pt A 1) z : SSet.{u}).Subcomplex}
    {T : (homL (X A) (pt A 0) z : SSet.{u}).Subcomplex}
    (hS : ∀ (n : ℕ) (g : (homL (X A) (pt A 1) z : SSet.{u}) _⦋n⦌),
      g ∈ S.obj (op ⦋n⦌) ↔ z = pt A 2)
    (hT : ∀ (n : ℕ) (g : (homL (X A) (pt A 0) z : SSet.{u}) _⦋n⦌),
      g ∈ T.obj (op ⦋n⦌) ↔ z = pt A 2) :
    ∃ φ : (S : SSet.{u}) ⟶ T, IsCategoricalEquivalence φ ∧
      ∀ (n : ℕ) (g : (S : SSet.{u}) _⦋n⦌), ∃ s : (X A) _⦋n + 2⦌,
        (X A).map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)).op s = arrow A ∧
          (X A).δ 0 s = g.1.1 ∧ (X A).δ 1 s = (φ.app _ g).1.1 := by
  by_cases hz : z = pt A 2
  · subst hz
    obtain rfl := eq_top_of_iff hS
    obtain rfl := eq_top_of_iff hT
    exact exists_fillers A
  · obtain rfl := eq_bot_of_iff hS hz
    obtain rfl := eq_bot_of_iff hT hz
    exact ⟨(Subcomplex.isInitialBot.uniqueUpToIso Subcomplex.isInitialBot).hom,
      isEquivalence_hoEHomMap_of_isIso _, fun _ g => g.2.elim⟩

end Marked

end ComplementaryLemmas.KilledLoop
