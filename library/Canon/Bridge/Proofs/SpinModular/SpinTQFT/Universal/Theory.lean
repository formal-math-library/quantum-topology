import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Product
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The super vector space theory of a channel

The product of super spaces is bijective on tensor products, the super space of the unit is the
line, and dual objects have dual super spaces: the super spaces of a channel form a field theory.

## Main results

* `Canon.SpinTQFT.Channel.bijective_lift_mul`, `Canon.SpinTQFT.Channel.superUnit` and
  `Canon.SpinTQFT.Channel.bijective_superPairing`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.SpinTQFT

/-- An element of a tensor product of vector spaces on which all products of two separating
families of functionals vanish is zero. -/
theorem tensor_eq_zero_of_forall {K M N ι κ : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (a : ι → M →ₗ[K] K) (b : κ → N →ₗ[K] K)
    (ha : ∀ m, (∀ i, a i m = 0) → m = 0) (hb : ∀ n, (∀ j, b j n = 0) → n = 0) {t : M ⊗[K] N}
    (h : ∀ i j, TensorProduct.lid K K (TensorProduct.map (a i) (b j) t) = 0) : t = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace K M
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := N) B
  refine e.injective (Finsupp.ext fun m => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine hb _ fun j => ?_
  have hz : (e t).sum (fun i x => b j x • B i) = 0 := by
    refine ha _ fun i => ?_
    rw [← h i j]
    conv_rhs => rw [← e.symm_apply_apply t]
    simp only [e, TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_cases hm : m ∈ (e t).support
  · exact linearIndependent_iff'.1 B.linearIndependent _ _ hz m hm
  · rw [Finsupp.notMem_support_iff.1 hm, map_zero]

namespace Channel

open Space ChannelBase

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (C : Channel τ) {X Y : 𝒞}

/-- A test of a tensor product that factors does not see two odd vectors. -/
theorem evaluate_tensor_oddOdd (y : X ⟶ 𝟙_ 𝒞) (z : Y ⟶ 𝟙_ 𝒞) {u : Space τ (X ⊗ C.obj)}
    (hu : u ∈ C.oddPart X) (w : Space τ (Y ⊗ C.obj)) :
    evaluate ((y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) (C.oddOdd u w) = 0 := by
  have h : evaluate ((y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) (Space.map (C.flips.app X ▷ Y) (C.oddOdd u w)) =
      evaluate ((y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) (C.oddOdd u w) := by
    rw [evaluate_map, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      C.flips.naturality, C.flips.app_unit, Category.comp_id, Category.id_comp]
  rw [← tensorHom_id, map_oddOdd, id_whiskerRight, map_id, LinearMap.id_apply] at h
  have hu' : Space.map (C.flips.app X ▷ C.obj) u = -u := by
    have := C.flips.map_app _ u
    rw [C.flips.app_tensor, tensorHom_def', ← map_map, C.mem_oddPart.1 hu, map_neg] at this
    linear_combination (norm := module) (-1 : ℂ) • this
  rw [hu', map_neg, LinearMap.neg_apply, map_neg] at h
  linear_combination (-2⁻¹ : ℂ) * h

/-- The test of an even and an odd vector does not see an odd and an even one. -/
theorem evaluate_tensor_oddEven (y : X ⟶ 𝟙_ 𝒞) (z : Y ⊗ C.obj ⟶ 𝟙_ 𝒞)
    {u : Space τ (X ⊗ C.obj)} (hu : u ∈ C.oddPart X) (b : Space τ Y) :
    evaluate ((α_ X Y C.obj).hom ≫ (y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) (C.oddEven u b) = 0 := by
  have h : evaluate ((α_ X Y C.obj).hom ≫ (y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom)
      (Space.map ((C.flips.app X ▷ Y) ▷ C.obj) (C.oddEven u b)) =
      evaluate ((α_ X Y C.obj).hom ≫ (y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) (C.oddEven u b) := by
    rw [evaluate_map, associator_naturality_left_assoc, ← tensorHom_id,
      ← Category.assoc (C.flips.app X ⊗ₘ _),
      tensorHom_comp_tensorHom, C.flips.naturality, C.flips.app_unit, Category.comp_id,
      Category.id_comp]
  rw [← tensorHom_id (C.flips.app X) Y, map_oddEven, map_id, LinearMap.id_apply] at h
  have hu' : Space.map (C.flips.app X ▷ C.obj) u = -u := by
    have := C.flips.map_app _ u
    rw [C.flips.app_tensor, tensorHom_def', ← map_map, C.mem_oddPart.1 hu, map_neg] at this
    linear_combination (norm := module) (-1 : ℂ) • this
  rw [hu', map_neg, LinearMap.neg_apply, map_neg] at h
  linear_combination (-2⁻¹ : ℂ) * h

/-- For two odd tests there is a test of two odd vectors side by side with the product as its
value, up to the value of the closed loop. -/
theorem exists_test_oddOdd (y : X ⊗ C.obj ⟶ 𝟙_ 𝒞) (z : Y ⊗ C.obj ⟶ 𝟙_ 𝒞) :
    ∃ T : Space τ (X ⊗ Y) →ₗ[ℂ] ℂ, (∀ a b, T (join a b) = 0) ∧ ∀ u ∈ C.oddPart X,
      ∀ w ∈ C.oddPart Y, T (C.oddOdd u w) = evaluate y u * evaluate z w := by
  obtain ⟨y', rfl⟩ := C.exists_bend_test y
  obtain ⟨z', rfl⟩ := C.exists_bend_test z
  set c := evaluate (ε_ C.obj C.obj) C.lp
  refine ⟨(c / 2) • (evaluate ((y' ⊗ₘ z') ≫ ε_ C.obj C.obj) ∘ₗ
    (LinearMap.id - Space.map (C.flips.app X ▷ Y))), fun a b => ?_, fun u hu w hw => ?_⟩
  · simp [map_flip_join]
  · refine C.eqOn_oddPart (W := ℂ)
      (f := (c / 2) • (evaluate ((y' ⊗ₘ z') ≫ ε_ C.obj C.obj) ∘ₗ
        (LinearMap.id - Space.map (C.flips.app X ▷ Y))) ∘ₗ C.oddOdd.flip w)
      (g := evaluate (z' ▷ C.obj ≫ ε_ C.obj C.obj) w • evaluate (y' ▷ C.obj ≫ ε_ C.obj C.obj))
      (fun f => ?_) hu |>.trans (mul_comm _ _)
    refine C.eqOn_oddPart (W := ℂ)
      (f := (c / 2) • (evaluate ((y' ⊗ₘ z') ≫ ε_ C.obj C.obj) ∘ₗ
        (LinearMap.id - Space.map (C.flips.app X ▷ Y))) ∘ₗ C.oddOdd (C.oddVector f))
      (g := evaluate (y' ▷ C.obj ≫ ε_ C.obj C.obj) (C.oddVector f) •
        evaluate (z' ▷ C.obj ≫ ε_ C.obj C.obj)) (fun g => ?_) hw |>.trans (mul_comm _ _)
    obtain ⟨a, ha, -⟩ := C.exists_smul_lp (f ≫ y')
    obtain ⟨b, hb, hb'⟩ := C.exists_smul_lp (g ≫ z')
    have base : C.oddOdd C.lp C.lp = C.lp := by
      have := congrArg Prod.fst C.mul_omega_omega
      simpa [omega] using this
    have ey : evaluate (y' ▷ C.obj ≫ ε_ C.obj C.obj) (C.oddVector f) = a * c := by
      rw [← evaluate_map, map_oddVector, oddVector, ha, map_smul, smul_eq_mul]
    have ez : evaluate (z' ▷ C.obj ≫ ε_ C.obj C.obj) (C.oddVector g) = b * c := by
      rw [← evaluate_map, map_oddVector, oddVector, hb, map_smul, smul_eq_mul]
    have eT : evaluate ((y' ⊗ₘ z') ≫ ε_ C.obj C.obj) (Space.map (f ⊗ₘ g) C.lp) = a * b * c := by
      rw [← evaluate_map, map_map, tensorHom_comp_tensorHom, tensorHom_def, ← map_map, ha,
        map_smul, hb', map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have eO : C.oddOdd (C.oddVector f) (C.oddVector g) = Space.map (f ⊗ₘ g) C.lp := by
      rw [oddVector, oddVector, ← map_oddOdd, base]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, eO, map_flip_map_lp, map_sub, map_neg, eT, ey, ez,
      smul_eq_mul]
    ring

/-- The product of super spaces is injective on tensor products. -/
theorem injective_lift_mul :
    Function.Injective (TensorProduct.lift (C.mul (X := X) (Y := Y))) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let fam : ∀ Z : 𝒞, (Z ⟶ 𝟙_ 𝒞) ⊕ (Z ⊗ C.obj ⟶ 𝟙_ 𝒞) → C.Super Z →ₗ[ℂ] ℂ := fun Z =>
    Sum.elim (fun y => evaluate y ∘ₗ LinearMap.fst ℂ _ _)
      (fun y => evaluate y ∘ₗ (C.oddPart Z).subtype ∘ₗ LinearMap.snd ℂ _ _)
  have sep : ∀ (Z : 𝒞) (m : C.Super Z), (∀ i, fam Z i m = 0) → m = 0 := fun Z m h =>
    Prod.ext (ext_evaluate fun y => (h (.inl y)).trans (map_zero _).symm)
      (Subtype.ext (ext_evaluate fun y => (h (.inr y)).trans (map_zero _).symm))
  refine tensor_eq_zero_of_forall (fam X) (fam Y) (sep X) (sep Y) fun i j => ?_
  suffices h : ∃ T : C.Super (X ⊗ Y) →ₗ[ℂ] ℂ,
      ∀ p q, T (C.mul p q) = fam X i p * fam Y j q by
    obtain ⟨T, hT⟩ := h
    have : (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map (fam X i) (fam Y j) =
        T ∘ₗ TensorProduct.lift C.mul := TensorProduct.ext' fun p q => by simp [hT]
    exact (LinearMap.congr_fun this t).trans (by rw [LinearMap.comp_apply, ht, map_zero])
  rcases i with y | y <;> rcases j with z | z
  · refine ⟨evaluate ((y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) ∘ₗ LinearMap.fst ℂ _ _, fun p q => ?_⟩
    simp [fam, C.evaluate_join, C.evaluate_tensor_oddOdd y z p.2.2]
  · refine ⟨evaluate ((α_ X Y C.obj).hom ≫ (y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) ∘ₗ
      (C.oddPart _).subtype ∘ₗ LinearMap.snd ℂ _ _, fun p q => ?_⟩
    simp only [fam, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, Submodule.subtype_apply, mul_snd, map_add,
      C.evaluate_tensor_oddEven y z p.2.2, add_zero, evenOdd_apply, evaluate_map,
      Iso.inv_hom_id_assoc, C.evaluate_join]
  · refine ⟨evaluate ((β_ X Y).hom ▷ C.obj ≫ (α_ Y X C.obj).hom ≫ (z ⊗ₘ y) ≫
      (λ_ (𝟙_ 𝒞)).hom) ∘ₗ (C.oddPart _).subtype ∘ₗ LinearMap.snd ℂ _ _, fun p q => ?_⟩
    have h₁ : evaluate ((β_ X Y).hom ▷ C.obj ≫ (α_ Y X C.obj).hom ≫ (z ⊗ₘ y) ≫
        (λ_ (𝟙_ 𝒞)).hom) (C.evenOdd p.1 q.2.1) = 0 := by
      rw [← evaluate_map, ← oddEven_apply]
      exact C.evaluate_tensor_oddEven z y q.2.2 p.1
    simp only [fam, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, Submodule.subtype_apply, mul_snd, map_add]
    rw [h₁, zero_add]
    simp only [oddEven_apply, evenOdd_apply, evaluate_map, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, C.evaluate_join]
    exact mul_comm _ _
  · obtain ⟨T, hT₀, hT⟩ := C.exists_test_oddOdd y z
    refine ⟨T ∘ₗ LinearMap.fst ℂ _ _, fun p q => ?_⟩
    simp [fam, hT₀, hT _ p.2.2 _ q.2.2]

/-- Half the sum of an odd vector and its flip at the first factor is in any subspace with all
products of an even and an odd vector. -/
theorem half_add_flip_mem (N : Submodule ℂ (Space τ ((X ⊗ Y) ⊗ C.obj)))
    (hN : ∀ a, ∀ v ∈ C.oddPart Y, C.evenOdd a v ∈ N) {w : Space τ ((X ⊗ Y) ⊗ C.obj)}
    (hw : w ∈ C.oddPart (X ⊗ Y)) :
    (2⁻¹ : ℂ) • (w + Space.map ((C.flips.app X ▷ Y) ▷ C.obj) w) ∈ N := by
  let Q := C.oddProj (X ⊗ Y) ∘ₗ
    ((2⁻¹ : ℂ) • (LinearMap.id + Space.map ((C.flips.app X ▷ Y) ▷ C.obj)))
  have hQ : Q w = (2⁻¹ : ℂ) • (w + Space.map ((C.flips.app X ▷ Y) ▷ C.obj) w) :=
    C.oddProj_of_mem (Submodule.smul_mem _ _ (add_mem hw (C.map_mem_oddPart _ hw)))
  have hw' : w = Space.map (α_ X Y C.obj).inv (Space.map (α_ X Y C.obj).hom w) := by
    rw [map_map, Iso.hom_inv_id, map_id, LinearMap.id_apply]
  suffices h : (⊤ : Submodule ℂ (Space τ (X ⊗ Y ⊗ C.obj))) ≤
      N.comap (Q ∘ₗ Space.map (α_ X Y C.obj).inv) by
    rw [← hQ, hw']
    exact h Submodule.mem_top
  refine (C.span_join_map_loop _ _).trans (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    show Q (Space.map (α_ X Y C.obj).inv (vector τ (side x y))) ∈ N
    have h : Q (Space.map (α_ X Y C.obj).inv (vector τ (side x y))) =
        C.evenOdd (vector τ x) (C.oddProj Y (vector τ y)) := by
      rw [← join_vector]
      have e : Space.map ((C.flips.app X ▷ Y) ▷ C.obj)
          (Space.map (α_ X Y C.obj).inv (join (vector τ x) (vector τ y))) =
          Space.map (α_ X Y C.obj).inv (join (vector τ x) (vector τ y)) := by
        rw [map_map, ← associator_inv_naturality_left, ← map_map, map_flip_join]
      have e' : ∀ a v, C.evenOdd a (C.oddProj Y v) =
          C.oddProj (X ⊗ Y) (C.evenOdd (X := X) a v) := fun a v => by
        simp only [oddProj_apply, map_smul, map_sub, evenOdd_apply]
        rw [map_map _ ((X ⊗ Y) ◁ C.phi), ← associator_inv_naturality_right, ← map_map,
          map_whiskerLeft_join]
      rw [e', evenOdd_apply]
      simp only [Q, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, e]
      congr 1
      module
    exact h ▸ hN _ _ (C.oddProj_mem _)
  · rintro _ ⟨⟨f, g⟩, rfl⟩
    show Q (Space.map (α_ X Y C.obj).inv (Space.map (f ⊗ₘ g) C.lp)) ∈ N
    have h : Q (Space.map (α_ X Y C.obj).inv (Space.map (f ⊗ₘ g) C.lp)) = 0 := by
      simp only [Q, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_map (α_ X Y C.obj).inv, ← associator_inv_naturality_left]
      rw [← map_map (C.flips.app X ▷ (Y ⊗ C.obj)), map_flip_map_lp, map_neg, add_neg_cancel,
        smul_zero, map_zero]
    exact h ▸ zero_mem N

/-- The product of super spaces is surjective on tensor products. -/
theorem surjective_lift_mul :
    Function.Surjective (TensorProduct.lift (C.mul (X := X) (Y := Y))) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  set S := LinearMap.range (TensorProduct.lift (C.mul (X := X) (Y := Y)))
  have mem : ∀ p q, C.mul p q ∈ S := fun p q => ⟨p ⊗ₜ q, by simp⟩
  have heven : (⊤ : Submodule ℂ (Space τ (X ⊗ Y))) ≤ S.comap (LinearMap.inl ℂ _ _) := by
    refine (C.span_join_map_loop X Y).trans
      (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      show ((vector τ (side x y), 0) : C.Super (X ⊗ Y)) ∈ S
      convert mem (vector τ x, 0) (vector τ y, 0) using 1
      refine Prod.ext ?_ (Subtype.ext ?_) <;> simp
    · rintro _ ⟨⟨f, g⟩, rfl⟩
      show ((Space.map (f ⊗ₘ g) C.lp, 0) : C.Super (X ⊗ Y)) ∈ S
      convert mem (C.superMap f C.omega) (C.superMap g C.omega) using 1
      rw [← superMap_mul, mul_omega_omega]
      refine Prod.ext ?_ (Subtype.ext ?_) <;> simp
  let N : Submodule ℂ (Space τ ((X ⊗ Y) ⊗ C.obj)) :=
    (S.comap (LinearMap.inr ℂ _ _)).map (C.oddPart (X ⊗ Y)).subtype
  have hN : ∀ a, ∀ v ∈ C.oddPart Y, C.evenOdd a v ∈ N := fun a v hv =>
    ⟨⟨_, C.evenOdd_mem a hv⟩, by
      show ((0, ⟨_, _⟩) : C.Super (X ⊗ Y)) ∈ S
      convert mem (a, 0) (0, ⟨v, hv⟩) using 1
      refine Prod.ext ?_ (Subtype.ext ?_) <;> simp, rfl⟩
  have hN' : ∀ b, ∀ v ∈ C.oddPart X,
      C.evenOdd b v ∈ N.comap (Space.map ((β_ Y X).hom ▷ C.obj)) := fun b v hv =>
    ⟨⟨_, C.oddEven_mem hv b⟩, by
      show ((0, ⟨_, _⟩) : C.Super (X ⊗ Y)) ∈ S
      convert mem (0, ⟨v, hv⟩) (b, 0) using 1
      refine Prod.ext ?_ (Subtype.ext ?_) <;> simp, rfl⟩
  rintro ⟨v, w, hw⟩ -
  have h₁ := C.half_add_flip_mem N hN hw
  have h₂ := C.half_add_flip_mem _ hN' (C.map_mem_oddPart (β_ X Y).hom hw)
  have hflip : Space.map (((β_ X Y).hom ≫ C.flips.app Y ▷ X ≫ (β_ Y X).hom) ▷ C.obj) w =
      -Space.map ((C.flips.app X ▷ Y) ▷ C.obj) w := by
    have e : C.flips.app (X ⊗ Y) ▷ C.obj =
        C.flips.app ((X ⊗ Y) ⊗ C.obj) ≫ (X ⊗ Y) ◁ C.phi := by
      rw [C.flips.app_tensor (X ⊗ Y), tensorHom_def, Category.assoc, ← whiskerLeft_comp,
        C.flips.app_app, whiskerLeft_id, Category.comp_id]
    have e' : (β_ X Y).hom ≫ C.flips.app Y ▷ X ≫ (β_ Y X).hom =
        C.flips.app X ▷ Y ≫ C.flips.app (X ⊗ Y) := by
      rw [BraidedCategory.braiding_naturality_left, SymmetricCategory.symmetry_assoc,
        C.flips.app_tensor, tensorHom_def, ← comp_whiskerRight_assoc, C.flips.app_app,
        id_whiskerRight, Category.id_comp]
    rw [e', comp_whiskerRight, ← map_map, e, ← map_map, C.flips.map_app,
      C.mem_oddPart.1 (C.map_mem_oddPart _ hw)]
  rw [Submodule.mem_comap, map_smul, map_add, map_map, map_map, map_map, ← comp_whiskerRight,
    ← comp_whiskerRight, ← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight,
    map_id, LinearMap.id_apply, hflip] at h₂
  obtain ⟨⟨u, hu⟩, hu', rfl⟩ : w ∈ N := by
    convert add_mem h₁ h₂ using 1
    module
  have hv : ((v, 0) : C.Super (X ⊗ Y)) ∈ S := heven (Submodule.mem_top (x := v))
  have hu'' : ((0, ⟨u, hu⟩) : C.Super (X ⊗ Y)) ∈ S := hu'
  simpa using add_mem hv hu''

/-- The product of super spaces as an isomorphism. -/
def mulEquiv (X Y : 𝒞) : C.Super X ⊗[ℂ] C.Super Y ≃ₗ[ℂ] C.Super (X ⊗ Y) :=
  LinearEquiv.ofBijective _ ⟨C.injective_lift_mul, C.surjective_lift_mul⟩

/-- The super space of the unit as the scalars. -/
def superUnit : C.Super (𝟙_ 𝒞) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofLinearMap ((unitEquiv C.tau_comp C.tau_id).toLinearMap ∘ₗ LinearMap.fst ℂ _ _)
    (LinearMap.toSpanSingleton ℂ _ C.one)
    (LinearMap.ext_ring (by simp [one, C.tau_id]))
    (LinearMap.ext fun v => (C.exists_smul_one v).symm)

theorem superUnit_apply (v : C.Super (𝟙_ 𝒞)) :
    C.superUnit v = unitEquiv C.tau_comp C.tau_id v.1 := rfl

theorem superUnit_symm_one : C.superUnit.symm 1 = C.one :=
  C.superUnit.symm_apply_eq.2 (by simp [superUnit_apply, one, C.tau_id])

/-- The super space of the unit is even. -/
theorem parity_unit (v : C.Super (𝟙_ 𝒞)) : C.parity _ v = v := by
  rw [C.exists_smul_one v, map_smul]
  simp [one]

/-- The number of a closed morphism is its value. -/
theorem superUnit_superMap_one (f : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) :
    C.superUnit (C.superMap f (C.superUnit.symm 1)) = τ f := by
  rw [superUnit_symm_one, superMap_closed, map_smul, superUnit_apply]
  simp [one, C.tau_id]

/-- The pairing of the super spaces of dual objects. -/
def superPairing (X Y : 𝒞) [ExactPairing X Y] : C.Super Y →ₗ[ℂ] C.Super X →ₗ[ℂ] ℂ :=
  C.mul.compr₂ (C.superUnit.toLinearMap ∘ₗ C.superMap (ε_ X Y))

theorem superPairing_apply {X Y : 𝒞} [ExactPairing X Y] (q : C.Super Y) (p : C.Super X) :
    C.superPairing X Y q p = C.superUnit (C.superMap (ε_ X Y) (C.mul q p)) := rfl

/-- Dual objects have dual super spaces. -/
theorem bijective_superPairing (X Y : 𝒞) [ExactPairing X Y] :
    Function.Bijective (C.superPairing X Y) := by
  obtain ⟨c, hc⟩ := C.surjective_lift_mul (C.superMap (η_ X Y) C.one)
  have hp : ∀ p : C.Super X, (∀ q, C.superPairing X Y q p = 0) → p = 0 := fun p h => by
    have e : p = C.superMap ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom)
        (C.mul (TensorProduct.lift C.mul c) p) := by
      rw [hc, mul_superMap_left, mul_one_left, superMap_superMap, superMap_superMap,
        ExactPairing.evaluation_coevaluation_assoc]
      simp
    rw [e, ← LinearMap.flip_apply (C.mul (X := X ⊗ Y))]
    clear e hc
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.lift.tmul, LinearMap.flip_apply, ← C.superMap_superMap (α_ X Y X).hom,
        C.superMap_associator_mul, ← C.superMap_superMap (X ◁ ε_ X Y), ← mul_superMap_right,
        C.superMap_rightUnitor_mul]
      exact (congrArg (· • a) (h b)).trans (zero_smul ℂ a)
    | add c d hc hd => simp only [map_add, hc, hd, add_zero]
  have hq : ∀ q : C.Super Y, (∀ p, C.superPairing X Y q p = 0) → q = 0 := fun q h => by
    have e : q = C.superMap ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)
        (C.mul q (TensorProduct.lift C.mul c)) := by
      rw [hc, mul_superMap_right, mul_one_right, superMap_superMap, superMap_superMap,
        ExactPairing.coevaluation_evaluation_assoc]
      simp
    rw [e]
    clear e hc
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.lift.tmul, ← C.superMap_associator_mul q a b, superMap_superMap,
        Iso.hom_inv_id_assoc, ← C.superMap_superMap (ε_ X Y ▷ Y), ← mul_superMap_left,
        C.superMap_leftUnitor_mul]
      exact (congrArg (· • b) (h a)).trans (zero_smul ℂ b)
    | add c d hc hd => simp only [map_add, hc, hd, add_zero]
  have := C.finite_super X
  have := C.finite_super Y
  have inj : Function.Injective (C.superPairing X Y) := (injective_iff_map_eq_zero _).2 fun q h =>
    hq q fun p => LinearMap.congr_fun h p
  have inj' : Function.Injective (C.superPairing X Y).flip :=
    (injective_iff_map_eq_zero _).2 fun p h => hp p fun q => LinearMap.congr_fun h q
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 inj⟩
  refine (LinearMap.finrank_le_finrank_of_injective inj).antisymm ?_
  rw [Subspace.dual_finrank_eq, ← Subspace.dual_finrank_eq (V := C.Super Y)]
  exact LinearMap.finrank_le_finrank_of_injective inj'

end Channel

end Canon.SpinTQFT

end
