/-
The unit of the Deligne product with morphisms in any universe: the finite sums of one line.
-/
import Canon.Lemmas.DeligneMonoidal.UnitObject
import Mathlib.Algebra.Field.ULift

/-!
# The unit category of the Deligne product

For a field `k` in the lowest universe, `DeligneUnit.Line k` has one object, with the lift of
`k` to the universe `v` as its endomorphisms, and `DeligneUnit.unitCat k` is its category of
finite sums.  So the unit of the Deligne product exists among the categories with morphisms in
any universe, where `Deligne.unitCat k` needs that universe to be the one of the field.  The
family `y ↦ 1 ⊠ y` is dense in `unitCat k ⊠ C`.
-/

universe v u

open CategoryTheory Bicategory Limits TensorCat

open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.Deligne

namespace BordismPresentation.DeligneUnit

variable (k : Type) [Field k]

/-- The line of a field at any universe of morphisms: the line of the lifted field. -/
abbrev Line : Type u := Deligne.Line.{v, u} (ULift.{v} k)

instance Line.linear : Linear k (Line.{v, u} k) where
  homModule _ _ := inferInstanceAs (Module k (ULift.{v} k))
  smul_comp _ _ _ r f g := ULift.down_injective (mul_assoc r f.down g.down)
  comp_smul _ _ _ f r g := ULift.down_injective (mul_left_comm f.down r g.down)

/-- The object `1` of the unit category. -/
noncomputable abbrev one : FinSum (Line.{v, u} k) := (FinSum.embedding _).obj Deligne.Line.pt

theorem one_hom_eq_smul (f : one.{v, u} k ⟶ one.{v, u} k) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨a, rfl⟩ := (FinSum.embedding (Line.{v, u} k)).map_surjective f
  refine ⟨a.down, ?_⟩
  rw [← (FinSum.embedding (Line.{v, u} k)).map_id, ← (FinSum.embedding (Line.{v, u} k)).map_smul]
  exact congrArg _ (ULift.down_injective (mul_one a.down)).symm

theorem smul_id_one_bijective : Function.Bijective fun a : k => a • 𝟙 (one.{v, u} k) := by
  refine ⟨fun a b h => ?_, fun f => (one_hom_eq_smul k f).imp fun _ e => e.symm⟩
  change a • 𝟙 (one.{v, u} k) = b • 𝟙 (one k) at h
  rw [← (FinSum.embedding (Line.{v, u} k)).map_id, ← (FinSum.embedding (Line.{v, u} k)).map_smul,
    ← (FinSum.embedding (Line.{v, u} k)).map_smul] at h
  exact (mul_one a).symm.trans
    ((congrArg ULift.down ((FinSum.embedding _).map_injective h)).trans (mul_one b))

theorem exists_biproduct_one (M : FinSum (Line.{v, u} k)) :
    ∃ (n : ℕ) (b : Bicone fun _ : Fin n => one.{v, u} k),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ M) :=
  ⟨M.length, FinSum.exists_bicone_single M⟩

theorem finiteDimensional_hom_unit (M N : FinSum (Line.{v, u} k)) :
    FiniteDimensional k (M ⟶ N) :=
  have : Module.Finite k (ULift.{v} k) := Module.Finite.equiv ULift.moduleEquiv.symm
  inferInstanceAs (Module.Finite k (Fin M.length → Fin N.length → ULift.{v} k))

theorem isFiniteSemisimpleCategory_unit :
    IsFiniteSemisimpleCategory (FinSum (Line.{v, u} k)) k := by
  classical
  have h1 : 𝟙 (one.{v, u} k) ≠ 0 := fun h =>
    one_ne_zero ((smul_id_one_bijective.{v, u} k).1
      (show (1 : k) • 𝟙 (one.{v, u} k) = (0 : k) • 𝟙 _ by rw [h, smul_zero, smul_zero]))
  refine isFiniteSemisimpleCategory_of_family (finiteDimensional_hom_unit k) (I := PUnit.{1})
    (X := fun _ => one k) (fun i j => ?_) (fun _ => h1) (fun _ => one_hom_eq_smul k) fun M => ?_
  · obtain rfl : i = j := Subsingleton.elim i j
    exact fun h => absurd rfl h
  · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := exists_biproduct_one k M
    exact ⟨{ n := n, idx := fun _ => PUnit.unit, ι := fun j => b.ι j ≫ e.hom
             π := fun j => e.inv ≫ b.π j
             ι_π := fun j => by simp
             ι_π_ne := fun i j h => by simp [b.ι_π, h]
             total := by
               have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
               simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h }⟩

/-- The unit category: finite sums of the line. -/
noncomputable abbrev unitCat : FinSemisimpleLinCat.{0, v, u} k where
  carrier := FinSum (Line.{v, u} k)
  homFinite := ⟨finiteDimensional_hom_unit k⟩
  finiteSemisimple := isFiniteSemisimpleCategory_unit k

/-- The line generates: a single point is dense among its finite sums. -/
theorem isLinearDense_one :
    IsLinearDense k
      (Functor.fromPUnit.{v} (Deligne.Line.pt : Line.{v, u} k) ⋙ FinSum.embedding _) := by
  have hpt : IsLinearDense k (Functor.fromPUnit.{v} (Deligne.Line.pt : Line.{v, u} k)) := by
    intro E _ _ _ F G _ _ _ _
    refine ⟨fun α β h => NatTrans.ext (funext fun ⟨⟩ => congrArg (fun t => NatTrans.app t ⟨⟨⟩⟩) h),
      fun τ => ⟨{ app := fun ⟨⟩ => τ.app ⟨⟨⟩⟩, naturality := fun ⟨⟩ ⟨⟩ a => ?_ }, ?_⟩⟩
    · have h : a = (a.down : k) • 𝟙 (Deligne.Line.pt : Line.{v, u} k) :=
        (ULift.down_injective (mul_one a.down)).symm
      rw [h, F.map_smul, G.map_smul, F.map_id, G.map_id, Linear.smul_comp, Linear.comp_smul]
      simp
    · ext ⟨⟨⟩⟩
      rfl
  intro E _ _ _ F G _ _ _ _
  exact hpt.comp (FinSum.isLinearDense_embedding k (Line.{v, u} k)) E F G

variable {k} [IsAlgClosed k]

/-- The family `y ↦ 1 ⊠ y`. -/
noncomputable abbrev pureLeft (C : FinSemisimpleLinCat.{0, v, u} k) :
    C.carrier ⥤ (prodObj (unitCat k) C).carrier :=
  tens ((Functor.const C.carrier).obj (one k)) (𝟭 C.carrier)

/-- The family `y ↦ 1 ⊠ y` is dense. -/
theorem denseLeft (C : FinSemisimpleLinCat.{0, v, u} k) : IsLinearDense k (pureLeft C) := by
  have hd := DeligneSum.isLinearDense_prod (C := (unitCat.{v, u} k).carrier) (D := C.carrier)
    (isLinearDense_one k) (IsLinearDense.id (k := k) (C := C.carrier))
  intro E _ _ _ F G _ _ _ _
  refine ⟨fun α β h => hd.ext fun ⟨⟨⟨⟩⟩, y⟩ => congrArg (fun t => NatTrans.app t y) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun p => τ.app p.2, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟨⟩⟩, y⟩ ⟨⟨⟨⟩⟩, y'⟩ f
    have e : (DeligneSum.box k (unitCat k).carrier C.carrier).map
        (((Functor.fromPUnit (Deligne.Line.pt : Line.{v, u} k) ⋙ FinSum.embedding _).prod
          (𝟭 C.carrier)).map f) = (pureLeft C).map f.2 :=
      congrArg (DeligneSum.box k (unitCat k).carrier C.carrier).map
        (Prod.ext ((FinSum.embedding (Line.{v, u} k)).map_id Deligne.Line.pt) rfl)
    exact ((congrArg (fun t => F.map t ≫ _) e).trans (τ.naturality f.2)).trans
      (congrArg (fun t => _ ≫ G.map t) e).symm
  · ext y
    exact hd.lift_app _ (⟨⟨⟩⟩, y)

end BordismPresentation.DeligneUnit
