/-
A product of pointed sets that is isomorphic to the coproduct, but not by the canonical maps.
-/
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Denumerable

/-!
# Countable pointed sets

The pointed sets that are trivial or countably infinite form a monoidal category by the product.
The unit is initial and the product of two of them is isomorphic to their coproduct, but the
canonical maps from two infinite ones to the product do not make it a coproduct.

## Main results

* `ComplementaryLemmas.CountablePointed.isInitial`: the unit is initial.
* `ComplementaryLemmas.CountablePointed.exists_isColimit`: the product is a coproduct, by some maps.
* `ComplementaryLemmas.CountablePointed.isEmpty_isColimit`: it is not a coproduct by the canonical maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace ComplementaryLemmas

/-- The pointed sets that are trivial or countably infinite. -/
def countablePointed : ObjectProperty Pointed.{0} := fun A =>
  Countable A ∧ (Subsingleton A ∨ Infinite A)

namespace CountablePointed

/-- The category of the pointed sets that are trivial or countably infinite. -/
abbrev Obj := countablePointed.FullSubcategory

/-- The trivial pointed set. -/
def trivial : Obj := ⟨⟨PUnit, .unit⟩, inferInstance, Or.inl inferInstance⟩

variable (A B : Obj)

instance : Countable A.obj := A.property.1

/-- The product of pointed sets. -/
def prod : Obj where
  obj := ⟨A.obj × B.obj, (A.obj.point, B.obj.point)⟩
  property := by
    refine ⟨inferInstanceAs (Countable (A.obj × B.obj)), ?_⟩
    rcases A.property.2 with hA | hA
    · rcases B.property.2 with hB | hB
      · exact Or.inl (inferInstanceAs (Subsingleton (A.obj × B.obj)))
      · exact Or.inr (Infinite.of_injective (Prod.mk A.obj.point) (Prod.mk_right_injective _))
    · exact Or.inr (Infinite.of_injective (fun a => (a, B.obj.point)) (Prod.mk_left_injective _))

/-- The coproduct of pointed sets: the pairs with a trivial coordinate. -/
def wedge : Obj where
  obj := ⟨{p : A.obj × B.obj // p.1 = A.obj.point ∨ p.2 = B.obj.point},
    (A.obj.point, B.obj.point), Or.inl rfl⟩
  property := by
    refine ⟨inferInstanceAs (Countable {p : A.obj × B.obj // _}), ?_⟩
    rcases A.property.2 with hA | hA
    · rcases B.property.2 with hB | hB
      · exact Or.inl (inferInstanceAs (Subsingleton {p : A.obj × B.obj // _}))
      · exact Or.inr (Infinite.of_injective (fun b => ⟨(A.obj.point, b), Or.inl rfl⟩)
          fun b b' h => congrArg (fun p => p.1.2) h)
    · exact Or.inr (Infinite.of_injective (fun a => ⟨(a, B.obj.point), Or.inr rfl⟩)
        fun a a' h => congrArg (fun p => p.1.1) h)

variable {A B}

/-- A pointed map. -/
def map (f : A.obj → B.obj) (h : f A.obj.point = B.obj.point) : A ⟶ B :=
  ObjectProperty.homMk ⟨f, h⟩

/-- Pointed maps with the same values are equal. -/
theorem hom_ext {f g : A ⟶ B} (h : ∀ a, f.hom.toFun a = g.hom.toFun a) : f = g :=
  ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext h))

/-- The trivial pointed set is terminal. -/
def isTerminal : IsTerminal trivial :=
  IsTerminal.ofUniqueHom (fun _ => map (fun _ => .unit) rfl) fun _ _ => rfl

/-- The trivial pointed set is initial. -/
def isInitial : IsInitial trivial :=
  IsInitial.ofUniqueHom (fun A => map (fun _ => A.obj.point) rfl)
    fun _ m => hom_ext fun _ => m.hom.map_point

/-- The projections of a product of pointed sets. -/
def fan (A B : Obj) : BinaryFan A B :=
  BinaryFan.mk (P := prod A B) (map Prod.fst rfl) (map Prod.snd rfl)

/-- The product of pointed sets is a product. -/
def isLimitFan (A B : Obj) : IsLimit (fan A B) :=
  BinaryFan.isLimitMk
    (fun s => map (fun a => (s.fst.hom.toFun a, s.snd.hom.toFun a))
      (Prod.ext s.fst.hom.map_point s.snd.hom.map_point))
    (fun _ => rfl) (fun _ => rfl) fun s _ h₁ h₂ => hom_ext fun a => Prod.ext
      (congrArg (fun f : s.pt ⟶ A => f.hom.toFun a) h₁)
      (congrArg (fun f : s.pt ⟶ B => f.hom.toFun a) h₂)

instance : CartesianMonoidalCategory Obj :=
  .ofChosenFiniteProducts ⟨_, isTerminal⟩ fun A B => ⟨fan A B, isLimitFan A B⟩

/-- The inclusions of the summands of a wedge of pointed sets. -/
def cofan (A B : Obj) : BinaryCofan A B :=
  BinaryCofan.mk (P := wedge A B) (map (fun a => ⟨(a, B.obj.point), Or.inr rfl⟩) rfl)
    (map (fun b => ⟨(A.obj.point, b), Or.inl rfl⟩) rfl)

open Classical in
/-- The wedge of pointed sets is a coproduct. -/
noncomputable def isColimitCofan (A B : Obj) : IsColimit (cofan A B) :=
  BinaryCofan.isColimitMk
    (fun s => map (fun p => if p.1.2 = B.obj.point then s.inl.hom.toFun p.1.1 else
      s.inr.hom.toFun p.1.2) ((if_pos rfl).trans s.inl.hom.map_point))
    (fun _ => hom_ext fun _ => if_pos rfl)
    (fun s => hom_ext fun b => by
      change (if b = _ then _ else _) = _
      split_ifs with h
      · obtain rfl := h
        exact s.inl.hom.map_point.trans s.inr.hom.map_point.symm
      · rfl)
    fun s m h₁ h₂ => hom_ext fun ⟨⟨a, b⟩, h⟩ => by
      change _ = (if b = _ then _ else _)
      split_ifs with hb
      · obtain rfl := hb
        exact congrArg (fun f : A ⟶ s.pt => f.hom.toFun a) h₁
      · obtain rfl := h.resolve_right hb
        exact congrArg (fun f : B ⟶ s.pt => f.hom.toFun b) h₂

open Classical in
/-- Infinite countable pointed sets are isomorphic, and trivial ones too. -/
theorem nonempty_iso (h : Infinite A.obj ↔ Infinite B.obj) : Nonempty (A ≅ B) := by
  obtain ⟨e⟩ : Nonempty (A.obj ≃ B.obj) := by
    by_cases hA : Infinite A.obj
    · have := h.1 hA
      exact nonempty_equiv_of_countable
    · have := A.property.2.resolve_right hA
      have := B.property.2.resolve_right fun hB => hA (h.2 hB)
      exact ⟨⟨fun _ => B.obj.point, fun _ => A.obj.point, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩⟩
  have he : (e.trans (Equiv.swap (e A.obj.point) B.obj.point)) A.obj.point = B.obj.point :=
    Equiv.swap_apply_left ..
  generalize e.trans (Equiv.swap (e A.obj.point) B.obj.point) = f at he
  exact ⟨⟨map f he, map f.symm (f.symm_apply_eq.2 he.symm), hom_ext f.symm_apply_apply,
    hom_ext f.apply_symm_apply⟩⟩

/-- The product of two of these pointed sets is a coproduct of them, by some pair of maps. -/
theorem exists_isColimit (A B : Obj) :
    ∃ c : BinaryCofan A B, c.pt = A ⊗ B ∧ Nonempty (IsColimit c) := by
  obtain ⟨e⟩ : Nonempty (wedge A B ≅ prod A B) := by
    refine nonempty_iso ⟨fun h => ?_, fun h => ?_⟩
    · exact Infinite.of_injective (fun p : (wedge A B).obj => p.1) Subtype.val_injective
    · rcases A.property.2 with hA | hA
      · rcases B.property.2 with hB | hB
        · exact (not_finite_iff_infinite.2 h (inferInstanceAs (Finite (A.obj × B.obj)))).elim
        · exact Infinite.of_injective (fun b => ⟨(A.obj.point, b), Or.inl rfl⟩)
            fun b b' h => congrArg (fun p => p.1.2) h
      · exact Infinite.of_injective (fun a => ⟨(a, B.obj.point), Or.inr rfl⟩)
          fun a a' h => congrArg (fun p => p.1.1) h
  have : IsIso (show (cofan A B).pt ⟶ A ⊗ B from e.hom) := e.isIso_hom
  exact ⟨(cofan A B).extend _, rfl, ⟨(isColimitCofan A B).extendIso (X := A ⊗ B) e.hom⟩⟩

/-- The canonical maps of two infinite pointed sets to their product do not make it a coproduct. -/
theorem isEmpty_isColimit (hA : Infinite A.obj) (hB : Infinite B.obj) {i : A ⟶ A ⊗ B}
    {j : B ⟶ A ⊗ B} (hi : (ρ_ A).hom ≫ i = A ◁ isInitial.to B)
    (hj : (λ_ B).hom ≫ j = isInitial.to A ▷ B) : IsEmpty (IsColimit (BinaryCofan.mk i j)) := by
  refine ⟨fun h => ?_⟩
  rw [← Iso.eq_inv_comp] at hi hj
  have hi' (a : A.obj) : i.hom.toFun a = (a, B.obj.point) := by
    rw [hi]
    rfl
  have hj' (b : B.obj) : j.hom.toFun b = (A.obj.point, b) := by
    rw [hj]
    rfl
  classical
  let f : A ⊗ B ⟶ A ⊗ B := map (A := prod A B) (B := prod A B)
    (fun p => if p.1 = A.obj.point ∨ p.2 = B.obj.point then p else (A.obj.point, B.obj.point))
    (if_pos (Or.inl rfl))
  have hf : 𝟙 _ = f := BinaryCofan.IsColimit.hom_ext h
    (hom_ext fun a => (hi' a).trans
      ((if_pos (Or.inr rfl)).symm.trans (congrArg f.hom.toFun (hi' a)).symm))
    (hom_ext fun b => (hj' b).trans
      ((if_pos (Or.inl rfl)).symm.trans (congrArg f.hom.toFun (hj' b)).symm))
  obtain ⟨a, ha⟩ := exists_ne A.obj.point
  obtain ⟨b, hb⟩ := exists_ne B.obj.point
  have h₁ : f.hom.toFun (a, b) = (A.obj.point, B.obj.point) := if_neg (not_or.2 ⟨ha, hb⟩)
  rw [← hf] at h₁
  exact ha (congrArg Prod.fst h₁)

end CountablePointed

end ComplementaryLemmas
