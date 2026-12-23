import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.CoendAlgebra.OfUniversal
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The coend algebra of a braided fusion category

In a fusion category over an algebraically closed field the coend `∫^V V* ⊗ V` is the finite
direct sum of the objects `a* ⊗ a`, `a` running over the classes of simple objects: the leg at `V`
is read off from a decomposition of `V` into simple objects, and Schur's lemma makes it dinatural.
Tensoring with an object is a left adjoint, so this object carries the coend algebra.

## Main statements

* `AGS.isLeftAdjoint_tensorLeft`: tensoring with an object is a left adjoint.
* `AGS.exists_universal_dinatural`: the sum of the `a* ⊗ a` is the coend.
* `AGS.nonempty_coendAlgebra_of_isFusion`: the coend algebra exists.
* `AGS.exists_biproduct_iso_coend`: every coend algebra is this sum, compatibly with the legs.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace AGS

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

include k in
/-- In a multitensor category tensoring with an object on the left is a left adjoint. -/
theorem isLeftAdjoint_tensorLeft [TensorCat.IsMultitensor k C] (X : C) :
    (tensorLeft X).IsLeftAdjoint := by
  obtain ⟨R⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := C)
  exact (tensorLeftAdjunction (ᘁX : C) X).isLeftAdjoint

omit [Linear k C] in
/-- The mate of a finite sum is the sum of the mates, for arbitrary right duals. -/
theorem rightAdjointMate_sum_of_hasRightDual [MonoidalPreadditive C] {ι : Type*} (s : Finset ι)
    {X Y : C} [HasRightDual X] [HasRightDual Y] (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => gᘁ) fun a b => by
    simp [rightAdjointMate, Preadditive.comp_add, Preadditive.add_comp]) f s

section Coend

variable [RightRigidCategory C] [IsAlgClosed k] [TensorCat.IsFusion k C] [HasFiniteBiproducts C]
  [Finite (TensorCat.SimpleClass C)]

include k in
/-- The sum of the objects `a* ⊗ a` over the classes of simple objects, with the legs given by
decompositions into simple objects, is the coend `∫^V V* ⊗ V`; at the representatives the legs
are the inclusions of the summands. -/
theorem exists_universal_dinatural :
    ∃ ι : ∀ (V : C) [HasRightDual V],
        Vᘁ ⊗ V ⟶ ⨁ fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out,
      (∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
        (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
          rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
        ∃! h : (⨁ fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) ⟶ M,
          ∀ (V : C) [HasRightDual V], ι V ≫ h = g V) ∧
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W) ∧
      ∀ a : TensorCat.SimpleClass C,
        ι a.out = biproduct.ι (fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) a := by
  classical
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  let D := fun V : C => (TensorCat.nonempty_decomposition_out k V).some
  let p := fun a : TensorCat.SimpleClass C =>
    biproduct.ι (fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) a
  -- maps between representatives are scalars, so the inclusions are dinatural for them
  have hp : ∀ (a b : TensorCat.SimpleClass C) (u : a.out ⟶ b.out),
      uᘁ ▷ a.out ≫ p a = (b.outᘁ : C) ◁ u ≫ p b := by
    intro a b u
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, rfl⟩ := FSymbol.exists_eq_smul_id_of_simple (k := k) a.out u
      rw [rightAdjointMate_smul k, rightAdjointMate_id, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
    · have hu : u = 0 := (TensorCat.SimpleClass.homOrthogonal_out hab).elim u 0
      rw [hu, show (0 : a.out ⟶ b.out)ᘁ = (0 : k) • (0 : a.out ⟶ b.out)ᘁ by
        rw [← rightAdjointMate_smul k, zero_smul], zero_smul, MonoidalPreadditive.zero_whiskerRight,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp, zero_comp]
  let L : ∀ (V : C) [HasRightDual V],
      Vᘁ ⊗ V ⟶ ⨁ fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out := fun V _ =>
    ∑ j, (((D V).ι j)ᘁ ⊗ₘ (D V).π j) ≫ p ((D V).idx j)
  have hL : ∀ (a : TensorCat.SimpleClass C), L a.out = p a := by
    intro a
    simp only [L]
    calc _ = ∑ j, (a.outᘁ : C) ◁ ((D a.out).π j ≫ (D a.out).ι j) ≫ p a :=
          Finset.sum_congr rfl fun j _ => by
            rw [tensorHom_def', Category.assoc, hp, MonoidalCategory.whiskerLeft_comp_assoc]
      _ = _ := by
          rw [← Preadditive.sum_comp, ← whiskerLeft_sum, (D a.out).total,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine ⟨L, fun M g hg => ?_, fun V W _ _ f => ?_, hL⟩
  · refine ⟨biproduct.desc fun a => g a.out, fun V _ => ?_, fun h hh => ?_⟩
    · simp only [L, p, Preadditive.sum_comp, Category.assoc, biproduct.ι_desc]
      calc _ = ∑ j, (Vᘁ : C) ◁ ((D V).π j ≫ (D V).ι j) ≫ g V :=
            Finset.sum_congr rfl fun j _ => by
              rw [tensorHom_def', Category.assoc, hg, MonoidalCategory.whiskerLeft_comp_assoc]
        _ = _ := by
            rw [← Preadditive.sum_comp, ← whiskerLeft_sum, (D V).total,
              MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · refine biproduct.hom_ext' _ _ fun a => ?_
      rw [biproduct.ι_desc, ← hh a.out, hL a]
  · simp only [L, Preadditive.comp_sum]
    calc _ = ∑ j, ∑ i, (rightAdjointMate ((D W).ι i) ⊗ₘ
            (D V).π j ≫ (D V).ι j ≫ f ≫ (D W).π i) ≫ p ((D W).idx i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          calc fᘁ ▷ V ≫ (((D V).ι j)ᘁ ⊗ₘ (D V).π j) ≫ p ((D V).idx j)
              = ((∑ i, ((D V).ι j ≫ f ≫ (D W).π i) ≫ (D W).ι i)ᘁ ⊗ₘ (D V).π j) ≫
                  p ((D V).idx j) := by
                have := (D W).comp_total ((D V).ι j ≫ f)
                simp only [Category.assoc] at this ⊢
                rw [this, whiskerRight_comp_tensorHom_assoc, ← comp_rightAdjointMate]
            _ = ∑ i, (rightAdjointMate ((D W).ι i) ⊗ₘ (D V).π j) ≫
                  ((D V).ι j ≫ f ≫ (D W).π i)ᘁ ▷ _ ≫ p ((D V).idx j) := by
                simp only [← Category.assoc, ← Preadditive.sum_comp]
                congr 1
                rw [rightAdjointMate_sum_of_hasRightDual, sum_tensor]
                simp only [comp_rightAdjointMate, tensorHom_comp_whiskerRight]
            _ = _ := Finset.sum_congr rfl fun i _ => by
                rw [hp, tensorHom_comp_whiskerLeft_assoc]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [whiskerLeft_comp_tensorHom_assoc, ← Preadditive.sum_comp, ← tensor_sum]
          congr 2
          exact (D V).total_comp _

variable [BraidedCategory C]

include k in
/-- A coend algebra of a braided fusion category is the direct sum of the `a* ⊗ a` over the
classes of simple objects, the inclusion of a summand being the leg at the simple object. -/
theorem exists_biproduct_iso_coend (F : BraidedCategory.CoendAlgebra C) :
    ∃ e : (⨁ fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) ≅ F.X,
      ∀ a, biproduct.ι (fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) a ≫ e.hom =
        F.ι a.out := by
  obtain ⟨ι, huniv, hdin, hι⟩ := exists_universal_dinatural k (C := C)
  obtain ⟨u, hu, -⟩ := huniv F.X (fun V _ => F.ι V) F.dinatural
  obtain ⟨w, hw⟩ := F.exists_desc (fun V _ => ι V) hdin
  refine ⟨⟨u, w, biproduct.hom_ext' _ _ fun a => ?_, F.hom_ext fun V _ => ?_⟩, fun a => ?_⟩
  · rw [← hι a, ← Category.assoc, hu, hw, Category.comp_id]
  · rw [← Category.assoc, hw, hu, Category.comp_id]
  · rw [← hι a]
    exact hu a.out

end Coend

include k in
/-- A braided fusion category over an algebraically closed field has a coend algebra. -/
theorem nonempty_coendAlgebra_of_isFusion [BraidedCategory C] [IsAlgClosed k]
    [TensorCat.IsFusion k C] [HasFiniteBiproducts C] [Finite (TensorCat.SimpleClass C)] :
    Nonempty (BraidedCategory.CoendAlgebra C) := by
  obtain ⟨R⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := C)
  have := fun X : C => isLeftAdjoint_tensorLeft k X
  obtain ⟨ι, huniv, hdin, -⟩ := exists_universal_dinatural k (C := C)
  exact BraidedCategory.CoendAlgebra.nonempty_of_universal ι huniv hdin

end AGS
