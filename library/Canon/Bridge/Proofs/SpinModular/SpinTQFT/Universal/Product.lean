import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Channel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The product of the super spaces of a channel

The super space of an object is its space, in even degree, and its odd part.  Products of vectors
side by side and the exchange of the channel make these a lax symmetric monoidal functor, with
the sign rule of Koszul.

## Main definitions

* `Canon.SpinTQFT.Channel.Super`, with `superMap`, `mul` and `parity`.

## Main results

* `Canon.SpinTQFT.Channel.superMap_mul`, `superMap_associator_mul`, `superMap_leftUnitor_mul`,
  `superMap_rightUnitor_mul`, `superMap_braiding_mul`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinTQFT.Channel

open Space ChannelBase

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (C : Channel τ) {X Y Z X' Y' : 𝒞}

omit [SymmetricCategory 𝒞] in
/-- A product with a vector on the left. -/
theorem join_vector_left (x : 𝟙_ 𝒞 ⟶ X) (w : Space τ Y) :
    join (vector τ x) w = Space.map ((λ_ Y).inv ≫ x ▷ Y) w := by
  have h : join (vector τ x) = Space.map (τ := τ) ((λ_ Y).inv ≫ x ▷ Y) :=
    hom_ext fun y => by rw [join_vector, map_vector, side_eq_left]
  exact LinearMap.congr_fun h w

/-- An even vector beside an odd one. -/
def evenOdd : Space τ X →ₗ[ℂ] Space τ (Y ⊗ C.obj) →ₗ[ℂ] Space τ ((X ⊗ Y) ⊗ C.obj) :=
  join.compr₂ (Space.map (α_ X Y C.obj).inv)

/-- An odd vector beside an even one. -/
def oddEven : Space τ (X ⊗ C.obj) →ₗ[ℂ] Space τ Y →ₗ[ℂ] Space τ ((X ⊗ Y) ⊗ C.obj) :=
  (C.evenOdd (X := Y) (Y := X)).flip.compr₂ (Space.map ((β_ Y X).hom ▷ C.obj))

/-- The morphism that joins two copies of the channel. -/
abbrev contract (X Y : 𝒞) : (X ⊗ C.obj) ⊗ Y ⊗ C.obj ⟶ X ⊗ Y :=
  tensorμ X C.obj Y C.obj ≫ (X ⊗ Y) ◁ ε_ C.obj C.obj ≫ (ρ_ (X ⊗ Y)).hom

/-- Two odd vectors side by side. -/
def oddOdd : Space τ (X ⊗ C.obj) →ₗ[ℂ] Space τ (Y ⊗ C.obj) →ₗ[ℂ] Space τ (X ⊗ Y) :=
  (-(evaluate (ε_ C.obj C.obj) C.lp)⁻¹) • join.compr₂ (Space.map (C.contract X Y))

theorem evenOdd_apply (a : Space τ X) (w : Space τ (Y ⊗ C.obj)) :
    C.evenOdd a w = Space.map (α_ X Y C.obj).inv (join a w) := rfl

theorem oddEven_apply (w : Space τ (X ⊗ C.obj)) (b : Space τ Y) :
    C.oddEven w b = Space.map ((β_ Y X).hom ▷ C.obj) (C.evenOdd b w) := rfl

theorem oddOdd_apply (u : Space τ (X ⊗ C.obj)) (w : Space τ (Y ⊗ C.obj)) :
    C.oddOdd u w =
      (-(evaluate (ε_ C.obj C.obj) C.lp)⁻¹) • Space.map (C.contract X Y) (join u w) := rfl

theorem evenOdd_mem (a : Space τ X) {w : Space τ (Y ⊗ C.obj)} (h : w ∈ C.oddPart Y) :
    C.evenOdd a w ∈ C.oddPart (X ⊗ Y) := by
  rw [mem_oddPart, evenOdd_apply, map_map, ← associator_inv_naturality_right, ← map_map,
    map_whiskerLeft_join, C.mem_oddPart.1 h, map_neg, map_neg]

theorem oddEven_mem {w : Space τ (X ⊗ C.obj)} (h : w ∈ C.oddPart X) (b : Space τ Y) :
    C.oddEven w b ∈ C.oddPart (X ⊗ Y) :=
  C.map_mem_oddPart _ (C.evenOdd_mem b h)

theorem map_evenOdd (f : X ⟶ X') (g : Y ⟶ Y') (a : Space τ X) (w : Space τ (Y ⊗ C.obj)) :
    Space.map ((f ⊗ₘ g) ▷ C.obj) (C.evenOdd a w) =
      C.evenOdd (Space.map f a) (Space.map (g ▷ C.obj) w) := by
  rw [evenOdd_apply, evenOdd_apply, ← map_join, map_map, map_map, ← tensorHom_id, ← tensorHom_id,
    associator_inv_naturality]

theorem map_oddEven (f : X ⟶ X') (g : Y ⟶ Y') (w : Space τ (X ⊗ C.obj)) (b : Space τ Y) :
    Space.map ((f ⊗ₘ g) ▷ C.obj) (C.oddEven w b) =
      C.oddEven (Space.map (f ▷ C.obj) w) (Space.map g b) := by
  rw [oddEven_apply, oddEven_apply, ← map_evenOdd, map_map, map_map, ← comp_whiskerRight,
    ← comp_whiskerRight, BraidedCategory.braiding_naturality]

theorem map_oddOdd (f : X ⟶ X') (g : Y ⟶ Y') (u : Space τ (X ⊗ C.obj))
    (w : Space τ (Y ⊗ C.obj)) :
    Space.map (f ⊗ₘ g) (C.oddOdd u w) =
      C.oddOdd (Space.map (f ▷ C.obj) u) (Space.map (g ▷ C.obj) w) := by
  have h : C.contract X Y ≫ (f ⊗ₘ g) = ((f ▷ C.obj) ⊗ₘ (g ▷ C.obj)) ≫ C.contract X' Y' := by
    rw [contract, contract, ← tensorHom_id, ← tensorHom_id]
    conv_rhs => rw [tensorμ_natural_assoc, id_tensorHom_id, tensorHom_id]
    simp only [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  rw [oddOdd_apply, oddOdd_apply, map_smul, ← map_join, map_map, map_map, h]

/-- The super space of an object: its space and its odd part. -/
abbrev Super (X : 𝒞) : Type v := Space τ X × C.oddPart X

/-- The linear map of a morphism on super spaces. -/
def superMap (f : X ⟶ Y) : C.Super X →ₗ[ℂ] C.Super Y :=
  (Space.map f).prodMap ((Space.map (f ▷ C.obj)).restrict fun _ => C.map_mem_oddPart f)

@[simp]
theorem superMap_apply_fst (f : X ⟶ Y) (p : C.Super X) :
    (C.superMap f p).1 = Space.map f p.1 := rfl

@[simp]
theorem superMap_apply_snd (f : X ⟶ Y) (p : C.Super X) :
    ((C.superMap f p).2 : Space τ (Y ⊗ C.obj)) = Space.map (f ▷ C.obj) p.2 := rfl

@[simp]
theorem superMap_id (p : C.Super X) : C.superMap (𝟙 X) p = p := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [id_whiskerRight]

theorem superMap_superMap (f : X ⟶ Y) (g : Y ⟶ Z) (p : C.Super X) :
    C.superMap g (C.superMap f p) = C.superMap (f ≫ g) p := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [map_map, comp_whiskerRight]

/-- The parity: the sign on the odd part. -/
def parity (X : 𝒞) : C.Super X →ₗ[ℂ] C.Super X :=
  LinearMap.id.prodMap (-LinearMap.id)

@[simp]
theorem parity_apply (p : C.Super X) : C.parity X p = (p.1, -p.2) := rfl

/-- The product on super spaces. -/
def mul : C.Super X →ₗ[ℂ] C.Super Y →ₗ[ℂ] C.Super (X ⊗ Y) :=
  LinearMap.mk₂ ℂ
    (fun p q => (join p.1 q.1 + C.oddOdd p.2.1 q.2.1,
      ⟨C.evenOdd p.1 q.2.1 + C.oddEven p.2.1 q.1,
        add_mem (C.evenOdd_mem _ q.2.2) (C.oddEven_mem p.2.2 _)⟩))
    (fun p p' q => Prod.ext (by simp; abel) (Subtype.ext (by simp; abel)))
    (fun r p q => Prod.ext (by simp) (Subtype.ext (by simp)))
    (fun p q q' => Prod.ext (by simp; abel) (Subtype.ext (by simp; abel)))
    (fun r p q => Prod.ext (by simp) (Subtype.ext (by simp)))

@[simp]
theorem mul_fst (p : C.Super X) (q : C.Super Y) :
    (C.mul p q).1 = join p.1 q.1 + C.oddOdd p.2.1 q.2.1 := rfl

@[simp]
theorem mul_snd (p : C.Super X) (q : C.Super Y) :
    ((C.mul p q).2 : Space τ ((X ⊗ Y) ⊗ C.obj)) =
      C.evenOdd p.1 q.2.1 + C.oddEven p.2.1 q.1 := rfl

/-- The product is natural. -/
theorem superMap_mul (f : X ⟶ X') (g : Y ⟶ Y') (p : C.Super X) (q : C.Super Y) :
    C.superMap (f ⊗ₘ g) (C.mul p q) = C.mul (C.superMap f p) (C.superMap g q) := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;>
    simp [map_join, map_oddOdd, map_evenOdd, map_oddEven]

theorem mul_superMap_left (f : X ⟶ X') (p : C.Super X) (q : C.Super Y) :
    C.mul (C.superMap f p) q = C.superMap (f ▷ Y) (C.mul p q) := by
  rw [← tensorHom_id, superMap_mul, superMap_id]

theorem mul_superMap_right (g : Y ⟶ Y') (p : C.Super X) (q : C.Super Y) :
    C.mul p (C.superMap g q) = C.superMap (X ◁ g) (C.mul p q) := by
  rw [← id_tensorHom, superMap_mul, superMap_id]

/-- The product is even. -/
theorem parity_mul (p : C.Super X) (q : C.Super Y) :
    C.mul (C.parity X p) (C.parity Y q) = C.parity (X ⊗ Y) (C.mul p q) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  simp
  abel

/-- The unit vector. -/
def one : C.Super (𝟙_ 𝒞) := (vector τ (𝟙 _), 0)

/-- The loop as an odd vector of the channel. -/
def omega : C.Super C.obj := (0, ⟨C.lp, C.lp_mem⟩)

theorem superMap_one (x : 𝟙_ 𝒞 ⟶ X) : C.superMap x C.one = (vector τ x, 0) := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [one]

theorem superMap_omega (f : C.obj ⟶ X) :
    C.superMap f C.omega = (0, ⟨C.oddVector f, C.oddVector_mem f⟩) := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [omega, oddVector]

/-- Linear maps on a super space that agree on the images of the two generators are equal. -/
theorem super_hom_ext {W : Type*} [AddCommGroup W] [Module ℂ W] {f g : C.Super X →ₗ[ℂ] W}
    (h₀ : ∀ x : 𝟙_ 𝒞 ⟶ X, f (C.superMap x C.one) = g (C.superMap x C.one))
    (h₁ : ∀ x : C.obj ⟶ X, f (C.superMap x C.omega) = g (C.superMap x C.omega)) : f = g := by
  refine LinearMap.prod_ext (hom_ext fun x => ?_) (LinearMap.ext fun w => ?_)
  · have := h₀ x
    rwa [superMap_one] at this
  · have h : Submodule.map (C.oddPart X).subtype
        (LinearMap.eqLocus (f ∘ₗ LinearMap.inr ℂ _ _) (g ∘ₗ LinearMap.inr ℂ _ _)) =
        C.oddPart X := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, -, rfl⟩
        exact v.2
      · conv_lhs => rw [C.oddPart_eq_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨x, rfl⟩
        have := h₁ x
        rw [superMap_omega] at this
        exact ⟨⟨_, C.oddVector_mem x⟩, this, rfl⟩
    have hw : (w : Space τ (X ⊗ C.obj)) ∈ _ := h.ge w.2
    obtain ⟨v, hv, hvw⟩ := hw
    obtain rfl : v = w := Subtype.ext hvw
    exact hv

/-- The unit vector is a left unit. -/
theorem mul_one_left (q : C.Super Y) : C.mul C.one q = C.superMap (λ_ Y).inv q := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [one, join_vector_left]
  · simp [one, evenOdd_apply, join_vector_left, map_map]

/-- The unit vector is a right unit. -/
theorem mul_one_right (p : C.Super X) : C.mul p C.one = C.superMap (ρ_ X).inv p := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · have h : ∀ a : Space τ X, join a (vector τ (𝟙 (𝟙_ 𝒞))) = Space.map (ρ_ X).inv a := fun a => by
      rw [← map_braiding_join, join_vector_left, map_map, id_whiskerRight, Category.comp_id,
        leftUnitor_inv_braiding]
    simp [one, h]
  · simp [one, oddEven_apply, evenOdd_apply, join_vector_left, map_map]

/-- The square of the generator of odd degree is the loop. -/
theorem mul_omega_omega : C.mul C.omega C.omega = (C.lp, 0) := by
  refine Prod.ext ?_ (Subtype.ext (by simp [omega]))
  have h : Space.map (C.contract C.obj C.obj) C.lp₂ =
      -(evaluate (ε_ C.obj C.obj) C.lp • C.lp) := by
    rw [contract, ← map_map, map_tensorμ_join_loop, map_neg, ← map_map, map_whiskerLeft_join,
      map_rightUnitor_join C.tau_comp C.tau_id]
    congr 2
    exact (evaluate_map _ _ _).trans (by rw [Category.comp_id])
  simp [omega, oddOdd_apply, h, smul_smul, C.evaluate_loop_ne_zero]

private theorem associator_omega :
    C.superMap (α_ C.obj C.obj C.obj).hom (C.mul (C.mul C.omega C.omega) C.omega) =
      C.mul C.omega (C.mul C.omega C.omega) := by
  rw [mul_omega_omega]
  refine Prod.ext (by simp [omega]) (Subtype.ext ?_)
  simp only [superMap_apply_snd, mul_snd, omega, ZeroMemClass.coe_zero, map_zero,
    add_zero, zero_add, oddEven_apply, evenOdd_apply]
  have h : (β_ (C.obj ⊗ C.obj) C.obj).hom =
      C.swapRight ≫ C.swapLeft ≫ (α_ C.obj C.obj C.obj).hom := by
    simp [swapRight, swapLeft, BraidedCategory.braiding_tensor_left_hom]
  change _ = Space.map ((β_ (C.obj ⊗ C.obj) C.obj).hom ▷ C.obj) C.row
  rw [h, comp_whiskerRight, comp_whiskerRight, ← map_map, ← map_map, map_swapRight_row, map_neg,
    map_swapLeft_row, neg_neg]

/-- The unit vector spans the super space of the unit. -/
theorem exists_smul_one (v : C.Super (𝟙_ 𝒞)) :
    v = unitEquiv C.tau_comp C.tau_id v.1 • C.one := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · refine (unitEquiv C.tau_comp C.tau_id).injective ?_
    simp [one, C.tau_id]
  · have h := C.mem_oddPart.1 v.2.2
    have h' : (𝟙_ 𝒞) ◁ C.phi = C.flips.app (𝟙_ 𝒞 ⊗ C.obj) := by
      rw [C.flips.app_tensor, C.flips.app_unit, id_tensorHom]
    rw [h', C.flips.map_app] at h
    have h0 : (v.2 : Space τ (𝟙_ 𝒞 ⊗ C.obj)) = 0 := by
      linear_combination (norm := module) (2⁻¹ : ℂ) • h
    simp [one, h0]

private theorem superMap_associator_mul_superMap {A B D : 𝒞} (a : A ⟶ X) (b : B ⟶ Y)
    (d : D ⟶ Z) (p : C.Super A) (q : C.Super B) (r : C.Super D)
    (h : C.superMap (α_ A B D).hom (C.mul (C.mul p q) r) = C.mul p (C.mul q r)) :
    C.superMap (α_ X Y Z).hom (C.mul (C.mul (C.superMap a p) (C.superMap b q))
      (C.superMap d r)) = C.mul (C.superMap a p) (C.mul (C.superMap b q) (C.superMap d r)) := by
  rw [← C.superMap_mul a b p q, ← C.superMap_mul (a ⊗ₘ b) d, ← C.superMap_mul b d q r,
    ← C.superMap_mul a (b ⊗ₘ d) p]
  calc _ = C.superMap (((a ⊗ₘ b) ⊗ₘ d) ≫ (α_ X Y Z).hom) (C.mul (C.mul p q) r) :=
        C.superMap_superMap _ _ _
    _ = C.superMap ((α_ A B D).hom ≫ (a ⊗ₘ (b ⊗ₘ d))) (C.mul (C.mul p q) r) := by
        rw [associator_naturality]
    _ = _ := (C.superMap_superMap _ _ _).symm.trans (congrArg _ h)

private theorem superMap_associator_mul_of_left {A B : 𝒞} (a : A ⟶ X) (b : B ⟶ Y)
    (p : C.Super A) (q : C.Super B) (r : C.Super Z)
    (h : ∀ r : C.Super (𝟙_ 𝒞), C.superMap (α_ A B _).hom (C.mul (C.mul p q) r) =
      C.mul p (C.mul q r))
    (h' : C.superMap (α_ A B _).hom (C.mul (C.mul p q) C.omega) = C.mul p (C.mul q C.omega)) :
    C.superMap (α_ X Y Z).hom (C.mul (C.mul (C.superMap a p) (C.superMap b q)) r) =
      C.mul (C.superMap a p) (C.mul (C.superMap b q) r) := by
  exact LinearMap.congr_fun (C.super_hom_ext
    (f := C.superMap (α_ X Y Z).hom ∘ₗ C.mul (C.mul (C.superMap a p) (C.superMap b q)))
    (g := C.mul (C.superMap a p) ∘ₗ C.mul (C.superMap b q))
    (fun d => C.superMap_associator_mul_superMap a b d p q C.one (h _))
    (fun d => C.superMap_associator_mul_superMap a b d p q C.omega h')) r

/-- The product is associative. -/
theorem superMap_associator_mul (p : C.Super X) (q : C.Super Y) (r : C.Super Z) :
    C.superMap (α_ X Y Z).hom (C.mul (C.mul p q) r) = C.mul p (C.mul q r) := by
  have one_l : ∀ {Y Z : 𝒞} (q : C.Super Y) (r : C.Super Z),
      C.superMap (α_ (𝟙_ 𝒞) Y Z).hom (C.mul (C.mul C.one q) r) = C.mul C.one (C.mul q r) :=
    fun {Y Z} q r => by
      rw [mul_one_left, mul_one_left, mul_superMap_left, superMap_superMap]
      congr 2
      monoidal
  have one_m : ∀ {X Z : 𝒞} (p : C.Super X) (r : C.Super Z),
      C.superMap (α_ X (𝟙_ 𝒞) Z).hom (C.mul (C.mul p C.one) r) = C.mul p (C.mul C.one r) :=
    fun {X Z} p r => by
      rw [mul_one_left, mul_one_right, mul_superMap_left, mul_superMap_right, superMap_superMap]
      congr 2
      monoidal
  have one_r : ∀ {X Y : 𝒞} (p : C.Super X) (q : C.Super Y),
      C.superMap (α_ X Y (𝟙_ 𝒞)).hom (C.mul (C.mul p q) C.one) = C.mul p (C.mul q C.one) :=
    fun {X Y} p q => by
      rw [mul_one_right, mul_one_right, mul_superMap_right, superMap_superMap]
      congr 2
      monoidal
  have genQ : ∀ (a : C.obj ⟶ X) (q : C.Super Y) (r : C.Super Z),
      C.superMap (α_ X Y Z).hom (C.mul (C.mul (C.superMap a C.omega) q) r) =
        C.mul (C.superMap a C.omega) (C.mul q r) := fun a q r =>
    LinearMap.congr_fun (C.super_hom_ext
      (f := C.superMap (α_ X Y Z).hom ∘ₗ C.mul.flip r ∘ₗ C.mul (C.superMap a C.omega))
      (g := C.mul (C.superMap a C.omega) ∘ₗ C.mul.flip r)
      (fun b => C.superMap_associator_mul_of_left a b _ _ r (fun _ => one_m _ _) (one_m _ _))
      (fun b => C.superMap_associator_mul_of_left a b _ _ r (fun v => by
        rw [C.exists_smul_one v]
        simp only [map_smul, one_r]) C.associator_omega)) q
  exact LinearMap.congr_fun (C.super_hom_ext
    (f := C.superMap (α_ X Y Z).hom ∘ₗ C.mul.flip r ∘ₗ C.mul.flip q)
    (g := C.mul.flip (C.mul q r))
    (fun a => by
      show C.superMap (α_ X Y Z).hom (C.mul (C.mul (C.superMap a C.one) q) r) =
        C.mul (C.superMap a C.one) (C.mul q r)
      conv_lhs => rw [← C.superMap_id q]
      conv_rhs => rw [← C.superMap_id q]
      exact C.superMap_associator_mul_of_left a (𝟙 Y) C.one q r (fun _ => one_l _ _) (one_l _ _))
    (fun a => genQ a q r)) p

/-- The left unit law. -/
theorem superMap_leftUnitor_mul (v : C.Super (𝟙_ 𝒞)) (q : C.Super Y) :
    C.superMap (λ_ Y).hom (C.mul v q) = unitEquiv C.tau_comp C.tau_id v.1 • q := by
  conv_lhs => rw [C.exists_smul_one v]
  simp [mul_one_left, superMap_superMap]

/-- The right unit law. -/
theorem superMap_rightUnitor_mul (p : C.Super X) (v : C.Super (𝟙_ 𝒞)) :
    C.superMap (ρ_ X).hom (C.mul p v) = unitEquiv C.tau_comp C.tau_id v.1 • p := by
  conv_lhs => rw [C.exists_smul_one v]
  simp [mul_one_right, superMap_superMap]

private theorem map_braiding_oddOdd {u : Space τ (X ⊗ C.obj)} {w : Space τ (Y ⊗ C.obj)}
    (hu : u ∈ C.oddPart X) (hw : w ∈ C.oddPart Y) :
    Space.map (β_ X Y).hom (C.oddOdd u w) = -C.oddOdd w u := by
  have base : C.oddOdd C.lp C.lp = C.lp := by
    have := congrArg Prod.fst C.mul_omega_omega
    simpa [omega] using this
  refine C.eqOn_oddPart (f := Space.map (β_ X Y).hom ∘ₗ C.oddOdd.flip w) (g := -C.oddOdd w)
    (fun f => ?_) hu
  refine C.eqOn_oddPart (f := Space.map (β_ X Y).hom ∘ₗ C.oddOdd (C.oddVector f))
    (g := -C.oddOdd.flip (C.oddVector f)) (fun g => ?_) hw
  show Space.map (β_ X Y).hom (C.oddOdd (C.oddVector f) (C.oddVector g)) =
    -C.oddOdd (C.oddVector g) (C.oddVector f)
  rw [oddVector, oddVector, ← map_oddOdd, ← map_oddOdd, base, map_map,
    BraidedCategory.braiding_naturality, ← map_map, C.map_braiding_loop, map_neg]

/-- The braiding exchanges the factors, with a sign on two odd vectors. -/
theorem superMap_braiding_mul (p : C.Super X) (q : C.Super Y) :
    C.superMap (β_ X Y).hom (C.mul p q) =
      C.mul (q.1, 0) p + C.mul (0, q.2) (C.parity X p) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [map_braiding_join, C.map_braiding_oddOdd p.2.2 q.2.2]
  · simp [oddEven_apply, map_map, ← comp_whiskerRight]
    abel

/-- The linear map of a closed morphism is its value. -/
theorem superMap_closed (f : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) : C.superMap f C.one = τ f • C.one := by
  conv_lhs => rw [C.exists_smul_one (C.superMap f C.one), superMap_apply_fst]
  simp [one]

instance (X : 𝒞) : Module.Finite ℂ (Space τ (X ⊗ C.obj)) := C.finite _

/-- The super spaces have finite dimension. -/
theorem finite_super (X : 𝒞) : Module.Finite ℂ (C.Super X) :=
  have := C.finite X
  inferInstance

end Canon.SpinTQFT.Channel

end
