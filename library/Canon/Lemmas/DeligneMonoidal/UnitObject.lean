/-
The unit of the Deligne product: the finite sums of one line.
-/
import Canon.Lemmas.DeligneMonoidal.Points

/-!
# The unit category of the Deligne product

`Deligne.Line k` has one object, with the field `k` as its endomorphisms, and `Deligne.unitCat k`
is its category of finite sums: finite-dimensional vector spaces with a chosen basis.  The family
`y ↦ 1 ⊠ y` is dense in `unitCat k ⊠ C`.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

/-- A linear category with one object whose endomorphisms are the scalars. -/
inductive Line (k : Type w) : Type u
  /-- The object. -/
  | pt

variable (k : Type w) [Field k]

instance Line.category : Category.{w} (Line.{w, u} k) where
  Hom _ _ := k
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

instance Line.preadditive : Preadditive (Line.{w, u} k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ := add_mul
  comp_add _ _ _ := mul_add

instance Line.linear : Linear k (Line.{w, u} k) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ r f g := mul_assoc r f g
  comp_smul _ _ _ f r g := mul_left_comm f r g

/-- The object `1` of the unit category. -/
noncomputable abbrev one : FinSum (Line.{w, u} k) := (FinSum.embedding _).obj Line.pt

theorem one_hom_eq_smul (f : one.{w, u} k ⟶ one.{w, u} k) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨a, rfl⟩ := (FinSum.embedding (Line.{w, u} k)).map_surjective f
  refine ⟨a, ?_⟩
  rw [← (FinSum.embedding (Line.{w, u} k)).map_id, ← (FinSum.embedding (Line.{w, u} k)).map_smul]
  exact congrArg _ (mul_one a).symm

theorem smul_id_one_bijective : Function.Bijective fun a : k => a • 𝟙 (one.{w, u} k) := by
  refine ⟨fun a b h => ?_, fun f => (one_hom_eq_smul k f).imp fun _ e => e.symm⟩
  change a • 𝟙 (one.{w, u} k) = b • 𝟙 (one k) at h
  rw [← (FinSum.embedding (Line.{w, u} k)).map_id, ← (FinSum.embedding (Line.{w, u} k)).map_smul,
    ← (FinSum.embedding (Line.{w, u} k)).map_smul] at h
  exact (mul_one a).symm.trans (((FinSum.embedding _).map_injective h).trans (mul_one b))

theorem exists_biproduct_one (M : FinSum (Line.{w, u} k)) :
    ∃ (n : ℕ) (b : Bicone fun _ : Fin n => one.{w, u} k),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ M) :=
  ⟨M.length, FinSum.exists_bicone_single M⟩

theorem finiteDimensional_hom_unit (M N : FinSum (Line.{w, u} k)) :
    FiniteDimensional k (M ⟶ N) :=
  inferInstanceAs (Module.Finite k (Fin M.length → Fin N.length → k))

theorem isFiniteSemisimpleCategory_unit :
    IsFiniteSemisimpleCategory (FinSum (Line.{w, u} k)) k := by
  classical
  have h1 : 𝟙 (one.{w, u} k) ≠ 0 := fun h =>
    one_ne_zero ((smul_id_one_bijective.{w, u} k).1
      (show (1 : k) • 𝟙 (one.{w, u} k) = (0 : k) • 𝟙 _ by rw [h, smul_zero, smul_zero]))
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
noncomputable abbrev unitCat : FinSemisimpleLinCat.{w, w, u} k where
  carrier := FinSum (Line.{w, u} k)
  homFinite := ⟨finiteDimensional_hom_unit k⟩
  finiteSemisimple := isFiniteSemisimpleCategory_unit k

/-- The line generates: a single point is dense among its finite sums. -/
theorem isLinearDense_one :
    IsLinearDense k
      (Functor.fromPUnit.{w} (Line.pt : Line.{w, u} k) ⋙ FinSum.embedding _) := by
  have hpt : IsLinearDense k (Functor.fromPUnit.{w} (Line.pt : Line.{w, u} k)) := by
    intro E _ _ _ F G _ _ _ _
    refine ⟨fun α β h => NatTrans.ext (funext fun ⟨⟩ => congrArg (fun t => NatTrans.app t ⟨⟨⟩⟩) h),
      fun τ => ⟨{ app := fun ⟨⟩ => τ.app ⟨⟨⟩⟩, naturality := fun ⟨⟩ ⟨⟩ a => ?_ }, ?_⟩⟩
    · have h : a = (a : k) • 𝟙 (Line.pt : Line.{w, u} k) := (mul_one a).symm
      rw [h, F.map_smul, G.map_smul, F.map_id, G.map_id, Linear.smul_comp, Linear.comp_smul]
      simp
    · ext ⟨⟨⟩⟩
      rfl
  intro E _ _ _ F G _ _ _ _
  exact hpt.comp (FinSum.isLinearDense_embedding k (Line.{w, u} k)) E F G

variable {k} [IsAlgClosed k]

/-- The family `y ↦ 1 ⊠ y`. -/
noncomputable abbrev pureLeft (C : FinSemisimpleLinCat.{w, w, u} k) :
    C.carrier ⥤ (prodObj (unitCat k) C).carrier :=
  tens ((Functor.const C.carrier).obj (one k)) (𝟭 C.carrier)

/-- The family `y ↦ 1 ⊠ y` is dense. -/
theorem denseLeft (C : FinSemisimpleLinCat.{w, w, u} k) : IsLinearDense k (pureLeft C) := by
  have hd := DeligneSum.isLinearDense_prod (C := (unitCat.{w, u} k).carrier) (D := C.carrier)
    (isLinearDense_one k) (IsLinearDense.id (k := k) (C := C.carrier))
  intro E _ _ _ F G _ _ _ _
  refine ⟨fun α β h => hd.ext fun ⟨⟨⟨⟩⟩, y⟩ => congrArg (fun t => NatTrans.app t y) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun p => τ.app p.2, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟨⟩⟩, y⟩ ⟨⟨⟨⟩⟩, y'⟩ f
    have e : (DeligneSum.box k (unitCat k).carrier C.carrier).map
        (((Functor.fromPUnit (Line.pt : Line.{w, u} k) ⋙ FinSum.embedding _).prod
          (𝟭 C.carrier)).map f) = (pureLeft C).map f.2 :=
      congrArg (DeligneSum.box k (unitCat k).carrier C.carrier).map
        (Prod.ext ((FinSum.embedding (Line.{w, u} k)).map_id Line.pt) rfl)
    exact ((congrArg (fun t => F.map t ≫ _) e).trans (τ.naturality f.2)).trans
      (congrArg (fun t => _ ≫ G.map t) e).symm
  · ext y
    exact hd.lift_app _ (⟨⟨⟩⟩, y)

end CategoryTheory.FinSemisimpleLinCat.Deligne
