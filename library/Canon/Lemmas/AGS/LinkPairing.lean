import Canon.Lemmas.AGS.DualEval
import Canon.Lemmas.AGS.LoopProjection
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Two linked loops pair the coend with itself without degeneracy

In a modular category the pairing of the coend given by two loops linked once is non-degenerate:
closing the second loop with the Kirby colour leaves, on each component, the projection on the
unit object, which the first loop detects.

## Main results

* `AGS.bijective_linkPairing`: non-degeneracy.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat

universe w v u

namespace AGS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

omit [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] in
/-- The transpose along a pairing is linear. -/
theorem isLinearMap_tensorRightHomEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    IsLinearMap k (tensorRightHomEquiv X Y Y' Z) where
  map_add f g := by simp [tensorRightHomEquiv]
  map_smul c f := by simp [tensorRightHomEquiv]

omit [IsAlgClosed k] [BraidedCategory C] [MonoidalLinear k C] in
include k in
/-- A morphism from the unit object to `a ⊗ bᘁ` vanishes for two different classes. -/
theorem unit_hom_eq_zero {a b : TensorCat.SimpleClass C} (h : a ≠ b)
    (q : 𝟙_ C ⟶ a.out ⊗ (b.outᘁ : C)) : q = 0 := by
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  rw [← (tensorRightHomEquiv (𝟙_ C) b.out (b.outᘁ : C) a.out).apply_symm_apply q]
  have hz : (tensorRightHomEquiv (𝟙_ C) b.out (b.outᘁ : C) a.out).symm q = 0 := by
    rw [← cancel_epi (λ_ b.out).inv, comp_zero]
    exact TensorCat.SimpleClass.homOrthogonal_out.eq_zero (Ne.symm h) _
  rw [hz]
  simp [tensorRightHomEquiv]

omit [BraidedCategory C] in
/-- A morphism from the unit object to `b ⊗ bᘁ` is a multiple of the coevaluation. -/
theorem exists_smul_coevaluation (b : TensorCat.SimpleClass C)
    (q : 𝟙_ C ⟶ b.out ⊗ (b.outᘁ : C)) : ∃ c : k, q = c • η_ b.out (b.outᘁ : C) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_id (k := k) b
    ((λ_ b.out).inv ≫ (tensorRightHomEquiv (𝟙_ C) b.out (b.outᘁ : C) b.out).symm q)
  refine ⟨c, ?_⟩
  rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id, Equiv.symm_apply_eq,
    (isLinearMap_tensorRightHomEquiv (k := k) _ _ _ _).map_smul] at hc
  rw [hc]
  congr 1
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- On `b ⊗ bᘁ` a map through the unit object that fixes the coevaluation is the coevaluation
after a non-zero multiple of the closing of `θ`. -/
theorem exists_eq_smul_closing (θ : 𝟭 C ≅ 𝟭 C) (b : TensorCat.SimpleClass C)
    (r : b.out ⊗ (b.outᘁ : C) ⟶ 𝟙_ C) (hη : η_ b.out (b.outᘁ : C) ≫ r ≫ η_ b.out (b.outᘁ : C) =
      η_ b.out (b.outᘁ : C)) :
    ∃ c : k, c ≠ 0 ∧
      r = c • @ExactPairing.evaluation C _ _ (b.outᘁ : C) b.out (twistedPairing θ b.out) := by
  let _ := twistedPairing θ b.out
  have h := Pivotal.whiskerRight_comp_evaluation_eq b.out (b.outᘁ : C) r
  obtain ⟨c, hc⟩ := exists_eq_smul_id (k := k) b ((ρ_ b.out).inv ≫
    b.out ◁ η_ (b.outᘁ : C) b.out ≫ (α_ b.out (b.outᘁ : C) b.out).inv ≫ r ▷ b.out ≫
      (λ_ b.out).hom)
  rw [hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp] at h
  refine ⟨c, fun h0 => ?_, h.symm⟩
  rw [← h, h0, zero_smul, zero_comp, comp_zero] at hη
  refine TensorCat.SimpleClass.id_out_ne_zero b ?_
  have hz := ExactPairing.evaluation_coevaluation b.out (b.outᘁ : C)
  rw [← hη] at hz
  simp only [MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
  calc 𝟙 b.out = (λ_ b.out).inv ≫ ((λ_ b.out).hom ≫ (ρ_ b.out).inv) ≫ (ρ_ b.out).hom := by simp
    _ = 0 := by rw [← hz, zero_comp, comp_zero]

variable [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]

/-- **Two linked loops pair the coend with itself without degeneracy.** -/
theorem bijective_linkPairing {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (F : CoendAlgebra C)
    (e : (⨁ fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) ≅ F.X)
    (he : ∀ a, biproduct.ι _ a ≫ e.hom = F.ι a.out)
    (loop : ∀ X : C, F.X ⊗ X ⟶ X) (ω : F.X ⊗ F.X ⟶ 𝟙_ C)
    (hloop : ∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
      (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom))
    (hω : ∀ (X : C) [HasRightDual X], F.X ◁ F.ι X ≫ ω = (α_ F.X (Xᘁ : C) X).inv ≫
      (β_ F.X (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ loop X ≫
        ε_ X (Xᘁ : C)) (Z : C) :
    Function.Bijective fun x : Z ⟶ F.X => x ▷ F.X ≫ ω := by
  classical
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  let f : (Z ⟶ F.X) →ₗ[k] (Z ⊗ F.X ⟶ 𝟙_ C) :=
    { toFun := fun x => x ▷ F.X ≫ ω
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let π : ∀ a : TensorCat.SimpleClass C, F.X ⟶ (a.outᘁ : C) ⊗ a.out :=
    fun a => e.inv ≫ biproduct.π _ a
  have htot : ∑ a, π a ≫ F.ι a.out = 𝟙 F.X := by
    have h₀ : ∑ a, biproduct.π (fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) a ≫
        biproduct.ι (fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) a = 𝟙 _ := by
      refine biproduct.hom_ext _ _ fun b => ?_
      rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single b]
      · rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
      · exact fun a _ ha => by rw [Category.assoc, biproduct.ι_π_ne _ ha, comp_zero]
      · exact fun hb => absurd (Finset.mem_univ b) hb
    have h₁ := congrArg (fun m => e.inv ≫ m ≫ e.hom) h₀
    simpa [π, Preadditive.comp_sum, Preadditive.sum_comp, he] using h₁
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    change x ▷ F.X ≫ ω = 0 at hx
    have hx' : ∀ X : C, x ▷ X ≫ loop X = 0 := fun X => by
      have h' := congrArg (fun m => Z ◁ F.ι X ≫ m) hx
      rw [whisker_exchange_assoc, hω, comp_zero, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, braiding_naturality_left, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← cancel_epi (α_ Z (Xᘁ : C) X).hom, comp_zero, Iso.hom_inv_id_assoc,
        ← cancel_epi ((β_ Z (Xᘁ : C)).inv ▷ X), comp_zero, inv_hom_whiskerRight_assoc,
        ← cancel_epi (α_ (Xᘁ : C) Z X).inv, comp_zero, Iso.inv_hom_id_assoc] at h'
      have h'' : dualEval X ((x ▷ X ≫ loop X) ≫ (ρ_ X).inv) = dualEval X 0 := by
        rw [dualEval_eq, dualEval_eq, MonoidalPreadditive.whiskerLeft_zero, zero_comp, ← h']
        monoidal
      have := dualEval_injective X h''
      rwa [← cancel_mono (ρ_ X).inv, zero_comp]
    have hclose : ∀ (W : C) (c : TensorCat.SimpleClass C),
        ∑ a, (x ≫ π a) ▷ W ≫ (α_ (a.outᘁ : C) a.out W).hom ≫
          dualEval a.out (loopAround θ c.out (a.out ⊗ W)) = 0 := by
      intro W c
      let _ := twistedPairing θ c.out
      have hG : ∀ a : TensorCat.SimpleClass C,
          ((x ≫ π a) ▷ W ≫ (α_ (a.outᘁ : C) a.out W).hom) ▷ c.out ≫
            ((α_ (a.outᘁ : C) (a.out ⊗ W) c.out).hom ≫
              (a.outᘁ : C) ◁ Pivotal.monodromy (a.out ⊗ W) c.out ≫
              (α_ (a.outᘁ : C) (a.out ⊗ W) c.out).inv) ≫ dualEval a.out (𝟙 _) ▷ c.out =
          (α_ Z W c.out).hom ≫ Z ◁ Pivotal.monodromy W c.out ≫ (α_ Z W c.out).inv ≫
            (β_ Z W).hom ▷ c.out ≫ (α_ W Z c.out).hom ≫
              W ◁ ((x ≫ π a) ▷ c.out ≫ F.ι a.out ▷ c.out ≫ loop c.out) := by
        intro a
        have hmon := monodromy_tensor_left (U := a.out) (V := W) (Q := c.out)
        have hconj := dualEval_conjLeft a.out W
          ((β_ a.out c.out).hom ≫ (β_ c.out a.out).hom)
        rw [← hloop a.out c.out] at hconj
        generalize x ≫ π a = y
        have hy : ∀ {M : C} (m : ((a.outᘁ : C) ⊗ a.out) ⊗ (W ⊗ c.out) ⟶ M),
            Z ◁ Pivotal.monodromy W c.out ≫ y ▷ (W ⊗ c.out) ≫ m =
              y ▷ (W ⊗ c.out) ≫ ((a.outᘁ : C) ⊗ a.out) ◁ Pivotal.monodromy W c.out ≫ m :=
          fun m => by rw [whisker_exchange_assoc]
        symm
        calc _ = (α_ Z W c.out).hom ≫ Z ◁ Pivotal.monodromy W c.out ≫ y ▷ (W ⊗ c.out) ≫
              ((α_ ((a.outᘁ : C) ⊗ a.out) W c.out).inv ≫
                (β_ ((a.outᘁ : C) ⊗ a.out) W).hom ▷ c.out ≫
                (α_ W ((a.outᘁ : C) ⊗ a.out) c.out).hom ≫
                W ◁ (F.ι a.out ▷ c.out ≫ loop c.out)) := by
              rw [MonoidalCategory.whiskerLeft_comp W (y ▷ c.out),
                ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
                ← braiding_naturality_left, comp_whiskerRight_assoc,
                ← associator_inv_naturality_left_assoc]
          _ = _ := by
              rw [← hconj, hy, associator_naturality_right_assoc, whiskerLeft_dualEval,
                Pivotal.monodromy, ← hmon, dualEval_eq, dualEval_eq]
              simp only [Pivotal.monodromy]
              monoidal
      have hzero : ∑ a, ((x ≫ π a) ▷ W ≫ (α_ (a.outᘁ : C) a.out W).hom) ▷ c.out ≫
            ((α_ (a.outᘁ : C) (a.out ⊗ W) c.out).hom ≫
              (a.outᘁ : C) ◁ Pivotal.monodromy (a.out ⊗ W) c.out ≫
              (α_ (a.outᘁ : C) (a.out ⊗ W) c.out).inv) ≫
            dualEval a.out (𝟙 _) ▷ c.out = 0 := by
        simp only [hG, ← Preadditive.comp_sum, ← whiskerLeft_sum]
        rw [show (∑ a, (x ≫ π a) ▷ c.out ≫ F.ι a.out ▷ c.out ≫ loop c.out) =
            (x ≫ ∑ a, π a ≫ F.ι a.out) ▷ c.out ≫ loop c.out by
          simp [Preadditive.comp_sum, Preadditive.sum_comp, sum_whiskerRight],
          htot, Category.comp_id, hx']
        simp
      have h' := congrArg (Pivotal.rightPartialTrace c.out (c.outᘁ : C)) hzero
      rw [Pivotal.rightPartialTrace_sum] at h'
      simp only [Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right] at h'
      simp only [Pivotal.rightPartialTrace_whiskerLeft, Category.assoc] at h'
      refine Eq.trans ?_ (h'.trans (by simp [Pivotal.rightPartialTrace]))
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [whiskerLeft_dualEval, Category.comp_id]
      rfl
    have hP : ∀ W : C, ∑ a, (x ≫ π a) ▷ W ≫ (α_ (a.outᘁ : C) a.out W).hom ≫
        dualEval a.out (loopProjection k θ (a.out ⊗ W)) = 0 := fun W => by
      have h' : ∑ c : TensorCat.SimpleClass C, ribbonScalarDim k θ c.out •
          ∑ a, (x ≫ π a) ▷ W ≫ (α_ (a.outᘁ : C) a.out W).hom ≫
            dualEval a.out (loopAround θ c.out (a.out ⊗ W)) = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hclose W c, smul_zero]
      rw [← smul_zero (premodularDim k θ)⁻¹, ← h', Finset.smul_sum]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dualEval_eq,
        whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    have hxb : ∀ b : TensorCat.SimpleClass C, x ≫ π b = 0 := by
      intro b
      let _ := twistedPairing θ b.out
      have h' := hP (b.outᘁ : C)
      rw [Finset.sum_eq_single b] at h'
      · obtain ⟨-, -, -, hfix, n, p, q, hpq⟩ :=
          exists_loopProjection h (b.out ⊗ (b.outᘁ : C))
        choose c hc using fun i => exists_smul_coevaluation (k := k) b (q i)
        have hr : loopProjection k θ (b.out ⊗ (b.outᘁ : C)) =
            (∑ i, c i • p i) ≫ η_ b.out (b.outᘁ : C) := by
          rw [hpq, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun i _ => by
            rw [hc i, Linear.comp_smul, Linear.smul_comp]
        have hη := hfix (η_ b.out (b.outᘁ : C))
        rw [hr] at hη h'
        obtain ⟨d, hd, hr'⟩ := exists_eq_smul_closing (k := k) θ b _ hη
        rw [hr'] at h'
        generalize x ≫ π b = y at h' ⊢
        have h'' : d • (tensorRightHomEquiv Z (b.outᘁ : C) b.out (b.outᘁ : C)).symm y = 0 := by
          rw [← h']
          have hzz : (b.outᘁ : C) ◁ η_ b.out (b.outᘁ : C) ≫ (α_ _ _ _).inv ≫
              ε_ b.out (b.outᘁ : C) ▷ (b.outᘁ : C) ≫ (λ_ (b.outᘁ : C)).hom =
                (ρ_ (b.outᘁ : C)).hom := by
            rw [ExactPairing.coevaluation_evaluation_assoc]
            simp
          simp only [dualEval_eq, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
            MonoidalCategory.whiskerLeft_comp, Category.assoc, Linear.comp_smul, hzz]
          simp [tensorRightHomEquiv]
        have h₀ := (smul_eq_zero.1 h'').resolve_left hd
        rw [Equiv.symm_apply_eq] at h₀
        rw [h₀]
        simp [tensorRightHomEquiv]
      · intro a _ ha
        obtain ⟨-, -, -, -, n, p, q, hpq⟩ := exists_loopProjection h (a.out ⊗ (b.outᘁ : C))
        rw [hpq, Finset.sum_eq_zero fun i _ => by
          rw [unit_hom_eq_zero (k := k) ha (q i), comp_zero]]
        simp [dualEval_eq]
      · exact fun hb => absurd (Finset.mem_univ b) hb
    rw [← Category.comp_id x, ← htot, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [← Category.assoc, hxb b, zero_comp]
  let Φ : ∀ a : TensorCat.SimpleClass C,
      (Z ⊗ ((a.outᘁ : C) ⊗ a.out) ⟶ 𝟙_ C) → (Z ⟶ (a.outᘁ : C) ⊗ a.out) := fun a y =>
    let _ := twistedPairing θ a.out
    tensorRightHomEquiv Z (a.outᘁ : C) a.out (a.outᘁ : C)
      (tensorRightHomEquiv (Z ⊗ (a.outᘁ : C)) a.out (a.outᘁ : C) (𝟙_ C)
        ((α_ _ _ _).hom ≫ y) ≫ (λ_ _).hom)
  have hΦinj : ∀ a, Function.Injective (Φ a) := fun a y y' hy => by
    have h₁ := (Equiv.injective _) hy
    have h₂ := (Equiv.injective _) ((cancel_mono _).1 h₁)
    exact (cancel_epi _).1 h₂
  have hΦlin : ∀ a, IsLinearMap k (Φ a) := fun a => by
    constructor <;> intros <;> simp [Φ, tensorRightHomEquiv]
  let g : (Z ⊗ F.X ⟶ 𝟙_ C) →ₗ[k] (Z ⟶ F.X) :=
    { toFun := fun y => ∑ a, Φ a (Z ◁ F.ι a.out ≫ y) ≫ F.ι a.out
      map_add' := fun y y' => by
        simp [(hΦlin _).map_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp [(hΦlin _).map_smul, Finset.smul_sum] }
  have hginj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun y hy => ?_
    have hπ : ∀ a b : TensorCat.SimpleClass C,
        F.ι a.out ≫ π b = biproduct.ι (fun a : TensorCat.SimpleClass C =>
          (a.outᘁ : C) ⊗ a.out) a ≫ biproduct.π _ b := fun a b => by
      simp [π, ← he]
    have hy' : ∀ b : TensorCat.SimpleClass C, Z ◁ F.ι b.out ≫ y = 0 := fun b => by
      refine hΦinj b ?_
      have h' := congrArg (fun m => m ≫ π b) hy
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.sum_comp, Category.assoc, hπ,
        zero_comp] at h'
      rw [Finset.sum_eq_single b (fun a _ ha => by rw [biproduct.ι_π_ne _ ha, comp_zero])
        (fun hb => absurd (Finset.mem_univ b) hb), biproduct.ι_π_self, Category.comp_id] at h'
      rw [h']
      exact ((hΦlin b).map_zero).symm
    calc y = Z ◁ (∑ a, π a ≫ F.ι a.out) ≫ y := by
          rw [htot, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = 0 := by
          rw [whiskerLeft_sum, Preadditive.sum_comp]
          exact Finset.sum_eq_zero fun a _ => by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hy' a, comp_zero]
  have hdim : Module.finrank k (Z ⟶ F.X) = Module.finrank k (Z ⊗ F.X ⟶ 𝟙_ C) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
      (LinearMap.finrank_le_finrank_of_injective hginj)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

end AGS
