import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Functor
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Module

/-!
# A channel for the odd sectors of the universal construction

On a symmetric monoidal category with natural monoidal involutions (flips) a self-dual object
`F` cuts out of the space of `X ⊗ F` the part on which the flip of `F` is `-1`, the odd part of
`X`.  A channel is such an object with a nonzero loop, odd under the symmetry, such that the
products of vectors and the images of the loop span the space of every tensor product.

## Main definitions

* `Canon.SpinTQFT.Flips`, `Canon.SpinTQFT.loop` and `Canon.SpinTQFT.Channel`.
* `Canon.SpinTQFT.Channel.oddPart` and `Canon.SpinTQFT.Channel.oddVector`.

## Main results

* `Canon.SpinTQFT.Channel.oddPart_eq_span`: the odd part comes from the loop.
* `Canon.SpinTQFT.Channel.map_tensorμ_join_loop`: exchanging the middle ends of two loops
  changes the sign.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinTQFT

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- A natural monoidal involution of the identity. -/
structure Flips (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞] where
  /-- The flip of an object. -/
  app : ∀ X : 𝒞, X ⟶ X
  /-- Flips commute with all morphisms. -/
  naturality : ∀ {X Y : 𝒞} (f : X ⟶ Y), app X ≫ f = f ≫ app Y
  /-- The flip of a tensor product is the tensor product of the flips. -/
  app_tensor : ∀ X Y : 𝒞, app (X ⊗ Y) = app X ⊗ₘ app Y
  /-- The flip of the unit is the identity. -/
  app_unit : app (𝟙_ 𝒞) = 𝟙 _
  /-- Flips are involutions. -/
  app_app : ∀ X : 𝒞, app X ≫ app X = 𝟙 X

/-- Flips act trivially on the spaces. -/
@[simp]
theorem Flips.map_app {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (fl : Flips 𝒞) (X : 𝒞) (v : Space τ X) :
    Space.map (fl.app X) v = v := by
  have h : Space.map (τ := τ) (fl.app X) = LinearMap.id :=
    Space.hom_ext fun x => by
      rw [Space.map_vector, ← fl.naturality, fl.app_unit, Category.id_comp, LinearMap.id_apply]
  exact LinearMap.congr_fun h v

/-- The coevaluation of a self-dual object made odd under the flip of one end. -/
def loop (τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ) (fl : Flips 𝒞) (F : 𝒞) [ExactPairing F F] : Space τ (F ⊗ F) :=
  (2⁻¹ : ℂ) • (Space.vector τ (η_ F F) - Space.map (F ◁ fl.app F) (Space.vector τ (η_ F F)))

/-- A self-dual object and flips, for a multiplicative `τ` with the value one on the empty
morphism. -/
structure ChannelBase (τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ) where
  /-- The flips. -/
  flips : Flips 𝒞
  /-- The object. -/
  obj : 𝒞
  /-- The object is its own dual. -/
  [pairing : ExactPairing obj obj]
  /-- The value of the empty morphism is one. -/
  tau_id : τ (𝟙 _) = 1
  /-- Values are multiplicative. -/
  tau_comp : ∀ f g, τ (f ≫ g) = τ f * τ g

namespace ChannelBase

open Space

variable {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (C : ChannelBase τ) {X Y : 𝒞}

instance : ExactPairing C.obj C.obj := C.pairing

/-- The flip of the object. -/
abbrev phi : C.obj ⟶ C.obj := C.flips.app C.obj

/-- The loop of the channel. -/
abbrev lp : Space τ (C.obj ⊗ C.obj) := loop τ C.flips C.obj

theorem map_left_vector_coevaluation :
    Space.map (C.phi ▷ C.obj) (vector τ (η_ C.obj C.obj)) =
      Space.map (C.obj ◁ C.phi) (vector τ (η_ C.obj C.obj)) := by
  conv_lhs => rw [← C.flips.map_app _ (vector τ (η_ C.obj C.obj)), map_map, C.flips.app_tensor,
    tensorHom_def', Category.assoc, ← comp_whiskerRight, C.flips.app_app, id_whiskerRight,
    Category.comp_id]

@[simp]
theorem map_right_lp : Space.map (C.obj ◁ C.phi) C.lp = -C.lp := by
  simp only [lp, loop, map_smul, map_sub, map_map, ← whiskerLeft_comp, C.flips.app_app,
    whiskerLeft_id, map_id, LinearMap.id_apply]
  module

@[simp]
theorem map_left_lp : Space.map (C.phi ▷ C.obj) C.lp = -C.lp := by
  simp only [lp, loop, map_smul, map_sub]
  rw [map_left_vector_coevaluation, map_map (C.obj ◁ C.phi), whisker_exchange, ← map_map,
    map_left_vector_coevaluation, map_map, ← whiskerLeft_comp, C.flips.app_app, whiskerLeft_id,
    map_id, LinearMap.id_apply]
  module

/-- The odd part of an object: the vectors beside the channel that its flip negates. -/
def oddPart (X : 𝒞) : Submodule ℂ (Space τ (X ⊗ C.obj)) :=
  LinearMap.ker (Space.map (X ◁ C.phi) + LinearMap.id)

theorem mem_oddPart {X : 𝒞} {w : Space τ (X ⊗ C.obj)} :
    w ∈ C.oddPart X ↔ Space.map (X ◁ C.phi) w = -w := by
  simp [oddPart, eq_neg_iff_add_eq_zero]

/-- The projection to the odd part. -/
def oddProj (X : 𝒞) : Space τ (X ⊗ C.obj) →ₗ[ℂ] Space τ (X ⊗ C.obj) :=
  (2⁻¹ : ℂ) • (LinearMap.id - Space.map (X ◁ C.phi))

theorem oddProj_apply {X : 𝒞} (w : Space τ (X ⊗ C.obj)) :
    C.oddProj X w = (2⁻¹ : ℂ) • (w - Space.map (X ◁ C.phi) w) := rfl

theorem oddProj_mem {X : 𝒞} (w : Space τ (X ⊗ C.obj)) : C.oddProj X w ∈ C.oddPart X := by
  rw [mem_oddPart, oddProj_apply, map_smul, map_sub, map_map, ← whiskerLeft_comp,
    C.flips.app_app, whiskerLeft_id, map_id, LinearMap.id_apply]
  module

theorem oddProj_of_mem {X : 𝒞} {w : Space τ (X ⊗ C.obj)} (h : w ∈ C.oddPart X) :
    C.oddProj X w = w := by
  rw [oddProj_apply, C.mem_oddPart.1 h]
  module

theorem oddProj_map {X Y : 𝒞} (f : X ⟶ Y) (w : Space τ (X ⊗ C.obj)) :
    C.oddProj Y (Space.map (f ▷ C.obj) w) = Space.map (f ▷ C.obj) (C.oddProj X w) := by
  simp only [oddProj_apply, map_smul, map_sub, map_map, whisker_exchange]

theorem map_mem_oddPart {X Y : 𝒞} (f : X ⟶ Y) {w : Space τ (X ⊗ C.obj)} (h : w ∈ C.oddPart X) :
    Space.map (f ▷ C.obj) w ∈ C.oddPart Y := by
  rw [← C.oddProj_of_mem h, ← oddProj_map]
  exact C.oddProj_mem _

theorem lp_mem : C.lp ∈ C.oddPart C.obj := C.mem_oddPart.2 C.map_right_lp

/-- The odd vector of a morphism from the channel. -/
def oddVector {X : 𝒞} (f : C.obj ⟶ X) : Space τ (X ⊗ C.obj) := Space.map (f ▷ C.obj) C.lp

theorem oddVector_mem {X : 𝒞} (f : C.obj ⟶ X) : C.oddVector f ∈ C.oddPart X :=
  C.map_mem_oddPart f C.lp_mem

theorem map_oddVector {X Y : 𝒞} (f : C.obj ⟶ X) (g : X ⟶ Y) :
    Space.map (g ▷ C.obj) (C.oddVector f) = C.oddVector (f ≫ g) := by
  rw [oddVector, oddVector, map_map, comp_whiskerRight]

/-- Every morphism from the unit to `X ⊗ F` is a bent morphism from `F` to `X`. -/
theorem exists_bend {X : 𝒞} (x : 𝟙_ 𝒞 ⟶ X ⊗ C.obj) :
    ∃ f : C.obj ⟶ X, η_ C.obj C.obj ≫ f ▷ C.obj = x := by
  refine ⟨(λ_ C.obj).inv ≫ x ▷ C.obj ≫ (α_ X C.obj C.obj).hom ≫ X ◁ ε_ C.obj C.obj ≫
    (ρ_ X).hom, ?_⟩
  calc
    _ = (ρ_ _).inv ≫ (𝟙_ 𝒞 ◁ η_ C.obj C.obj ≫ x ▷ (C.obj ⊗ C.obj)) ⊗≫
          X ◁ (ε_ C.obj C.obj ▷ C.obj) ⊗≫ 𝟙 _ := by monoidal
    _ = (ρ_ _).inv ≫ x ▷ 𝟙_ 𝒞 ⊗≫
          X ◁ (C.obj ◁ η_ C.obj C.obj ≫ (α_ _ _ _).inv ≫ ε_ C.obj C.obj ▷ C.obj) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = x := by
      rw [ExactPairing.coevaluation_evaluation]
      monoidal

/-- The odd part is spanned by the odd vectors of morphisms from the channel. -/
theorem oddPart_eq_span (X : 𝒞) :
    C.oddPart X = Submodule.span ℂ (Set.range fun f : C.obj ⟶ X => C.oddVector f) := by
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · rw [← C.oddProj_of_mem hw]
    have h : Submodule.map (C.oddProj X) (Submodule.span ℂ (Set.range (vector τ))) ≤
        Submodule.span ℂ (Set.range fun f : C.obj ⟶ X => C.oddVector f) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨f, rfl⟩ := C.exists_bend x
      rw [← map_vector, oddProj_map]
      exact Submodule.subset_span ⟨f, rfl⟩
    exact h ⟨w, by
      rw [show Submodule.span ℂ (Set.range (vector τ (X := X ⊗ C.obj))) = ⊤ from
        universalSpace.span_vector]
      trivial, rfl⟩
  · rintro _ ⟨f, rfl⟩
    exact C.oddVector_mem f

/-- Linear maps on an odd part that agree on the odd vectors are equal there. -/
theorem eqOn_oddPart {X : 𝒞} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f g : Space τ (X ⊗ C.obj) →ₗ[ℂ] W}
    (h : ∀ x : C.obj ⟶ X, f (C.oddVector x) = g (C.oddVector x))
    {w : Space τ (X ⊗ C.obj)} (hw : w ∈ C.oddPart X) : f w = g w := by
  rw [oddPart_eq_span] at hw
  exact LinearMap.eqOn_span (by rintro _ ⟨x, rfl⟩; exact h x) hw

/-- The flip of the first factor does not change a product. -/
theorem map_flip_join {X Y : 𝒞} (v : Space τ X) (w : Space τ Y) :
    Space.map (C.flips.app X ▷ Y) (join v w) = join v w := by
  rw [map_whiskerRight_join, C.flips.map_app]

/-- The flip of the first factor negates the images of the loop. -/
theorem map_flip_map_lp {X Y : 𝒞} (f : C.obj ⟶ X) (g : C.obj ⟶ Y) :
    Space.map (C.flips.app X ▷ Y) (Space.map (f ⊗ₘ g) C.lp) = -Space.map (f ⊗ₘ g) C.lp := by
  have h : (f ⊗ₘ g) ≫ C.flips.app X ▷ Y = C.phi ▷ C.obj ≫ (f ⊗ₘ g) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← C.flips.naturality, Category.comp_id, Category.id_comp]
  rw [map_map, h, ← map_map, map_left_lp, map_neg]

include C in
/-- The value of a test on two vectors side by side is the product of the values. -/
theorem evaluate_join (y : X ⟶ 𝟙_ 𝒞) (z : Y ⟶ 𝟙_ 𝒞) (a : Space τ X) (b : Space τ Y) :
    evaluate ((y ⊗ₘ z) ≫ (λ_ (𝟙_ 𝒞)).hom) (join a b) = evaluate y a * evaluate z b := by
  have hu : ∀ {W : 𝒞} (f : W ⟶ 𝟙_ 𝒞) (w : Space τ W),
      unitEquiv C.tau_comp C.tau_id (Space.map f w) = evaluate f w := fun f w =>
    (evaluate_map _ _ _).trans (by rw [Category.comp_id])
  rw [← hu, ← map_map, map_join, map_leftUnitor_join C.tau_comp C.tau_id, map_smul, hu, hu,
    smul_eq_mul]

/-- Every test of `X ⊗ F` is a bent morphism from `X` to `F`. -/
theorem exists_bend_test (y : X ⊗ C.obj ⟶ 𝟙_ 𝒞) :
    ∃ g : X ⟶ C.obj, g ▷ C.obj ≫ ε_ C.obj C.obj = y := by
  refine ⟨(ρ_ X).inv ≫ X ◁ η_ C.obj C.obj ≫ (α_ X C.obj C.obj).inv ≫ y ▷ C.obj ≫
    (λ_ C.obj).hom, ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η_ C.obj C.obj ▷ C.obj) ⊗≫
          (y ▷ (C.obj ⊗ C.obj) ≫ 𝟙_ 𝒞 ◁ ε_ C.obj C.obj) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ C.obj C.obj ▷ C.obj ≫ (α_ _ _ _).hom ≫ C.obj ◁ ε_ C.obj C.obj) ⊗≫
          y ▷ 𝟙_ 𝒞 ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = y := by
      rw [ExactPairing.evaluation_coevaluation]
      monoidal

end ChannelBase

variable [SymmetricCategory 𝒞]

/-- A channel of `τ`: a self-dual object with an odd loop, which with the products of vectors
spans the space of every tensor product, the spaces being finite dimensional. -/
structure Channel (τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ) extends ChannelBase τ where
  /-- The loop is odd under the symmetry. -/
  map_braiding_loop : Space.map (β_ obj obj).hom (loop τ flips obj) = -loop τ flips obj
  /-- The closed loop has a nonzero value. -/
  evaluate_loop_ne_zero : Space.evaluate (ε_ obj obj) (loop τ flips obj) ≠ 0
  /-- Endomorphisms of the object act on the loop by scalars. -/
  map_whiskerRight_loop_mem : ∀ f : obj ⟶ obj,
    Space.map (f ▷ obj) (loop τ flips obj) ∈ Submodule.span ℂ {loop τ flips obj}
  /-- Products and images of the loop span. -/
  span_join_map_loop : ∀ X Y : 𝒞, (⊤ : Submodule ℂ (Space τ (X ⊗ Y))) ≤
    Submodule.span ℂ (Set.range fun p : (𝟙_ 𝒞 ⟶ X) × (𝟙_ 𝒞 ⟶ Y) =>
        Space.vector τ (Space.side p.1 p.2)) ⊔
      Submodule.span ℂ (Set.range fun p : (obj ⟶ X) × (obj ⟶ Y) =>
        Space.map (p.1 ⊗ₘ p.2) (loop τ flips obj))
  /-- The spaces have finite dimension. -/
  finite : ∀ X : 𝒞, Module.Finite ℂ (Space τ X)

namespace Channel

open Space ChannelBase

variable {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (C : Channel τ)

theorem lp_ne_zero : C.lp ≠ 0 := fun h => C.evaluate_loop_ne_zero (by rw [← lp, h, map_zero])

/-- An endomorphism of the object acts on both ends of the loop by one scalar. -/
theorem exists_smul_lp (f : C.obj ⟶ C.obj) :
    ∃ c : ℂ, Space.map (f ▷ C.obj) C.lp = c • C.lp ∧ Space.map (C.obj ◁ f) C.lp = c • C.lp := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (C.map_whiskerRight_loop_mem f)
  refine ⟨c, hc.symm, ?_⟩
  have h := congrArg (Space.map (β_ C.obj C.obj).hom) hc.symm
  rw [map_map, BraidedCategory.braiding_naturality_left, ← map_map, map_smul,
    C.map_braiding_loop, map_neg, smul_neg, neg_inj] at h
  exact h

/-- Two loops side by side. -/
abbrev lp₂ : Space τ ((C.obj ⊗ C.obj) ⊗ C.obj ⊗ C.obj) := join C.lp C.lp

theorem lp₂_ne_zero : C.lp₂ ≠ 0 := by
  intro h
  have h' := congrArg (fun z => unitEquiv C.tau_comp C.tau_id (Space.map (λ_ (𝟙_ 𝒞)).hom
    (Space.map (ε_ C.obj C.obj ⊗ₘ ε_ C.obj C.obj) z))) h
  simp only [map_join, map_leftUnitor_join C.tau_comp C.tau_id, map_smul, smul_eq_mul,
    map_zero] at h'
  have hu : unitEquiv C.tau_comp C.tau_id (Space.map (ε_ C.obj C.obj) C.lp) =
      evaluate (ε_ C.obj C.obj) C.lp :=
    (evaluate_map _ _ _).trans (by rw [Category.comp_id])
  rw [hu, mul_self_eq_zero] at h'
  exact C.evaluate_loop_ne_zero h'

/-- A vector of four ends that is odd at the second and fourth end and even under the flip of
the first pair is a multiple of two loops. -/
theorem exists_smul_lp₂ {w : Space τ ((C.obj ⊗ C.obj) ⊗ C.obj ⊗ C.obj)}
    (h₁ : Space.map (C.flips.app (C.obj ⊗ C.obj) ▷ (C.obj ⊗ C.obj)) w = w)
    (h₂ : Space.map ((C.obj ◁ C.phi) ▷ (C.obj ⊗ C.obj)) w = -w)
    (h₄ : Space.map ((C.obj ⊗ C.obj) ◁ (C.obj ◁ C.phi)) w = -w) :
    ∃ c : ℂ, w = c • C.lp₂ := by
  let P₁ : Space τ ((C.obj ⊗ C.obj) ⊗ C.obj ⊗ C.obj) →ₗ[ℂ] _ :=
    (2⁻¹ : ℂ) • (LinearMap.id + Space.map (C.flips.app (C.obj ⊗ C.obj) ▷ (C.obj ⊗ C.obj)))
  let P₂ : Space τ ((C.obj ⊗ C.obj) ⊗ C.obj ⊗ C.obj) →ₗ[ℂ] _ :=
    (2⁻¹ : ℂ) • (LinearMap.id - Space.map ((C.obj ◁ C.phi) ▷ (C.obj ⊗ C.obj)))
  let P₄ : Space τ ((C.obj ⊗ C.obj) ⊗ C.obj ⊗ C.obj) →ₗ[ℂ] _ :=
    (2⁻¹ : ℂ) • (LinearMap.id - Space.map ((C.obj ⊗ C.obj) ◁ (C.obj ◁ C.phi)))
  have hw : P₄ (P₂ (P₁ w)) = w := by
    have e₁ : P₁ w = w := by
      simp only [P₁, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, h₁]
      module
    have e₂ : P₂ w = w := by
      simp only [P₂, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, h₂]
      module
    have e₄ : P₄ w = w := by
      simp only [P₄, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, h₄]
      module
    rw [e₁, e₂, e₄]
  suffices h : Submodule.map (P₄ ∘ₗ P₂ ∘ₗ P₁) ⊤ ≤ Submodule.span ℂ {C.lp₂} by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ⟨w, trivial, hw⟩)
    exact ⟨c, hc.symm⟩
  refine (Submodule.map_mono (C.span_join_map_loop _ _)).trans ?_
  rw [Submodule.map_sup, sup_le_iff, Submodule.map_span_le, Submodule.map_span_le]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℂ, C.oddProj C.obj (vector τ x) = a • C.lp := by
      obtain ⟨f, rfl⟩ := C.exists_bend x
      obtain ⟨a, ha, -⟩ := C.exists_smul_lp f
      exact ⟨a, by rw [← map_vector, oddProj_map]; exact ha⟩
    obtain ⟨b, hb⟩ : ∃ b : ℂ, C.oddProj C.obj (vector τ y) = b • C.lp := by
      obtain ⟨f, rfl⟩ := C.exists_bend y
      obtain ⟨b, hb, -⟩ := C.exists_smul_lp f
      exact ⟨b, by rw [← map_vector, oddProj_map]; exact hb⟩
    have h₁' : P₁ (join (vector τ x) (vector τ y)) = join (vector τ x) (vector τ y) := by
      simp only [P₁, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        map_flip_join]
      module
    have h₂' : ∀ u v, P₂ (join u v) = join (C.oddProj C.obj u) v := fun u v => by
      simp only [P₂, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, oddProj_apply,
        map_smul, map_sub, map_whiskerRight_join]
    have h₄' : ∀ u v, P₄ (join u v) = join u (C.oddProj C.obj v) := fun u v => by
      simp only [P₄, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, oddProj_apply,
        map_smul, map_sub, map_whiskerLeft_join]
    show (P₄ ∘ₗ P₂ ∘ₗ P₁) (vector τ (side x y)) ∈ _
    rw [← join_vector, LinearMap.comp_apply, LinearMap.comp_apply, h₁', h₂', h₄', ha, hb]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rintro _ ⟨⟨f, g⟩, rfl⟩
    have h₁' : P₁ (Space.map (f ⊗ₘ g) C.lp) = 0 := by
      simp only [P₁, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        map_flip_map_lp]
      module
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁', map_zero, map_zero]
    exact zero_mem _

/-- The morphism that puts two pairs of ends in a row. -/
abbrev toRow : (C.obj ⊗ C.obj) ⊗ C.obj ⊗ C.obj ⟶ ((C.obj ⊗ C.obj) ⊗ C.obj) ⊗ C.obj :=
  (α_ _ _ _).inv

/-- The exchange of the first two of three copies of the object. -/
def swapLeft : (C.obj ⊗ C.obj) ⊗ C.obj ⟶ (C.obj ⊗ C.obj) ⊗ C.obj :=
  (β_ C.obj C.obj).hom ▷ C.obj

/-- The exchange of the last two of three copies of the object. -/
def swapRight : (C.obj ⊗ C.obj) ⊗ C.obj ⟶ (C.obj ⊗ C.obj) ⊗ C.obj :=
  (α_ _ _ _).hom ≫ C.obj ◁ (β_ C.obj C.obj).hom ≫ (α_ _ _ _).inv

/-- Two loops in a row. -/
abbrev row : Space τ (((C.obj ⊗ C.obj) ⊗ C.obj) ⊗ C.obj) := Space.map C.toRow C.lp₂

theorem map_swapLeft_row : Space.map (C.swapLeft ▷ C.obj) C.row = -C.row := by
  have h : C.toRow ≫ C.swapLeft ▷ C.obj = (β_ C.obj C.obj).hom ▷ (C.obj ⊗ C.obj) ≫ C.toRow := by
    simp only [toRow, swapLeft]
    monoidal
  rw [map_map, h, ← map_map, map_whiskerRight_join, C.map_braiding_loop, map_neg,
    LinearMap.neg_apply, map_neg]

theorem toRow_swapRight :
    C.toRow ≫ C.swapRight ▷ C.obj = tensorμ C.obj C.obj C.obj C.obj ≫ C.toRow := by
  simp only [toRow, swapRight, tensorμ]
  monoidal

/-- Exchanging the middle ends of two loops changes the sign. -/
theorem map_tensorμ_join_loop :
    Space.map (tensorμ C.obj C.obj C.obj C.obj) C.lp₂ = -C.lp₂ := by
  have key : ∀ a b c d : C.obj ⟶ C.obj,
      Space.map ((a ⊗ₘ b) ⊗ₘ (c ⊗ₘ d)) (Space.map (tensorμ C.obj C.obj C.obj C.obj) C.lp₂) =
        Space.map (tensorμ C.obj C.obj C.obj C.obj)
          (join (Space.map (a ⊗ₘ c) C.lp) (Space.map (b ⊗ₘ d) C.lp)) := fun a b c d => by
    rw [map_map, ← tensorμ_natural, ← map_map, map_join]
  obtain ⟨e, he⟩ := C.exists_smul_lp₂
    (w := Space.map (tensorμ C.obj C.obj C.obj C.obj) C.lp₂)
    (by
      rw [C.flips.app_tensor, ← tensorHom_id, ← id_tensorHom_id, key, tensorHom_id,
        map_left_lp, map_neg, map_neg, map_neg, LinearMap.neg_apply, map_neg, neg_neg])
    (by
      rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom_id, key, id_tensorHom_id, map_id,
        LinearMap.id_apply, tensorHom_id, map_left_lp, map_neg, map_neg])
    (by
      rw [← id_tensorHom, ← id_tensorHom_id, ← id_tensorHom, key, id_tensorHom_id, map_id,
        LinearMap.id_apply, id_tensorHom, map_right_lp, map_neg, map_neg])
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [zero_smul] at he
    refine C.lp₂_ne_zero ?_
    have h := congrArg (Space.map (tensorδ C.obj C.obj C.obj C.obj)) he
    rwa [map_map, tensorμ_tensorδ, map_id, LinearMap.id_apply, map_zero] at h
  have ht : Space.map (C.swapRight ▷ C.obj) C.row = e • C.row := by
    rw [map_map, toRow_swapRight, ← map_map, he, map_smul]
  have hst : C.swapLeft ≫ C.swapRight ≫ C.swapLeft = C.swapRight ≫ C.swapLeft ≫ C.swapRight := by
    have := BraidedCategory.yang_baxter C.obj C.obj C.obj
    calc C.swapLeft ≫ C.swapRight ≫ C.swapLeft = (α_ _ _ _).hom ≫ ((α_ _ _ _).inv ≫
          (β_ C.obj C.obj).hom ▷ C.obj ≫ (α_ _ _ _).hom ≫ C.obj ◁ (β_ C.obj C.obj).hom ≫
            (α_ _ _ _).inv ≫ (β_ C.obj C.obj).hom ▷ C.obj ≫ (α_ _ _ _).hom) ≫
              (α_ _ _ _).inv := by
          simp [swapLeft, swapRight]
      _ = _ := by
          rw [this]
          simp [swapLeft, swapRight]
  have h := congrArg (fun q => Space.map (q ▷ C.obj) C.row) hst
  simp only [comp_whiskerRight, ← map_map, map_swapLeft_row, ht,
    map_neg, map_smul, smul_neg, neg_neg, smul_smul] at h
  have hJ : C.row ≠ 0 := fun h0 => C.lp₂_ne_zero (by
    have := congrArg (Space.map (α_ (C.obj ⊗ C.obj) C.obj C.obj).hom) h0
    rwa [map_map, toRow, Iso.inv_hom_id, map_id, LinearMap.id_apply, map_zero] at this)
  rw [← neg_smul] at h
  have h' : e * (e + 1) = 0 := by linear_combination smul_left_injective ℂ hJ h
  rw [he, eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h').resolve_left he0), neg_one_smul]

theorem map_swapRight_row : Space.map (C.swapRight ▷ C.obj) C.row = -C.row := by
  rw [map_map, toRow_swapRight, ← map_map, map_tensorμ_join_loop, map_neg]

end Channel

end Canon.SpinTQFT

end
