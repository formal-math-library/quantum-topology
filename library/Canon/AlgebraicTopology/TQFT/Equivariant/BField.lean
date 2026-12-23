import Canon.RingTheory.Frobenius.GroupAlgebra
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.CategoryTheory.Action
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination


open scoped TensorProduct

universe u

noncomputable section

namespace CategoryTheory

variable (K : Type*) [CommRing K] (C : Type*) [Category C]

def categoryAlgebra : NonUnitalSubalgebra K (Module.End K ((Σ x y : C, x ⟶ y) →₀ K)) :=
  NonUnitalAlgebra.adjoin K (Set.range (pathAlgebraOp K (C := C)))

variable {C}

abbrev IsComposite (a b c : Σ x y : C, x ⟶ y) : Prop :=
  ∃ h : b.2.1 = a.1, c = ⟨b.1, a.2.1, b.2.2 ≫ eqToHom h ≫ a.2.2⟩

variable (C) in
structure BField where
  line : (Σ x y : C, x ⟶ y) → ModuleCat.{u} ℂ
  finrank_line : ∀ f, Module.finrank ℂ (line f) = 1
  mul : ∀ a b c, IsComposite a b c → line a ⊗[ℂ] line b ≃ₗ[ℂ] line c
  mul_assoc : ∀ a b c ab bc abc (h₁ : IsComposite a b ab) (h₂ : IsComposite ab c abc)
    (h₃ : IsComposite b c bc) (h₄ : IsComposite a bc abc) (x : line a) (y : line b) (z : line c),
    mul ab c abc h₂ (mul a b ab h₁ (x ⊗ₜ y) ⊗ₜ z) = mul a bc abc h₄ (x ⊗ₜ mul b c bc h₃ (y ⊗ₜ z))

namespace BField

structure Iso (B B' : BField.{u} C) where
  app : ∀ f, B.line f ≃ₗ[ℂ] B'.line f
  map_mul : ∀ a b c (h : IsComposite a b c) (x : B.line a) (y : B.line b),
    app c (B.mul a b c h (x ⊗ₜ y)) = B'.mul a b c h (app a x ⊗ₜ app b y)

open scoped Classical in
def leftMul (B : BField.{u} C) (a : Σ x y : C, x ⟶ y) (ℓ : B.line a) :
    Module.End ℂ (Π₀ f, B.line f) :=
  DFinsupp.lsum ℕ fun n => if h : n.2.1 = a.1 then
    DFinsupp.lsingle (M := fun f => B.line f) ⟨n.1, a.2.1, n.2.2 ≫ eqToHom h ≫ a.2.2⟩ ∘ₗ
      (B.mul a n _ ⟨h, rfl⟩).toLinearMap ∘ₗ TensorProduct.mk ℂ (B.line a) (B.line n) ℓ
    else 0

def twistedCategoryAlgebra (B : BField.{u} C) :
    NonUnitalSubalgebra ℂ (Module.End ℂ (Π₀ f, B.line f)) :=
  NonUnitalAlgebra.adjoin ℂ {T | ∃ a ℓ, T = B.leftMul a ℓ}

end BField

end CategoryTheory

structure ActionBField (G X : Type*) [Group G] [MulAction G X] where
  b : X → G → G → ℂˣ
  cocycle : ∀ x g₁ g₂ g₃, b (g₁ • x) g₃ g₂ * b x (g₃ * g₂) g₁ = b x g₃ (g₂ * g₁) * b x g₂ g₁
  one_left : ∀ x g, b x 1 g = 1
  one_right : ∀ x g, b x g 1 = 1

namespace ActionBField

open CategoryTheory

variable {G X : Type*} [Group G] [MulAction G X] (B : ActionBField G X)

def toBField : BField.{0} (ActionCategory G X) where
  line _ := ModuleCat.of ℂ ℂ
  finrank_line _ := Module.finrank_self ℂ
  mul a b _ _ := (TensorProduct.lid ℂ ℂ).trans
    (LinearEquiv.smulOfUnit (B.b b.1.back a.2.2.val b.2.2.val))
  mul_assoc := by
    rintro ⟨a₀, a₁, ga⟩ ⟨b₀, b₁, gb⟩ ⟨c₀, c₁, gc⟩ ab bc abc ⟨e₁, rfl⟩ ⟨e₂, rfl⟩ ⟨e₃, rfl⟩ -
      x y z
    dsimp only at e₁ e₂ e₃ ⊢
    subst e₁ e₃
    have hc : gc.val • c₀.back = c₁.back := gc.2
    have key := congrArg Units.val (B.cocycle c₀.back gc.val gb.val ga.val)
    rw [hc, Units.val_mul, Units.val_mul] at key
    simp only [LinearEquiv.trans_apply, TensorProduct.lid_tmul, ActionCategory.comp_val,
      eqToHom_refl, Category.id_comp]
    change (B.b c₀.back (ga.val * gb.val) gc.val : ℂ) * ((B.b c₁.back ga.val gb.val : ℂ) *
        (x * y) * z) = (B.b c₀.back ga.val (gb.val * gc.val) : ℂ) *
        (x * ((B.b c₀.back gb.val gc.val : ℂ) * (y * z)))
    linear_combination (x * y * z) * key

def crossedOp (f : X → ℂ) (g : G) : Module.End ℂ (G →₀ (X → ℂ)) :=
  Finsupp.lsum ℂ fun h => Finsupp.lsingle (g * h) ∘ₗ
    LinearMap.mulLeft ℂ (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ) * f x) ∘ₗ
      LinearMap.funLeft ℂ ℂ (fun x : X => g⁻¹ • x)

def twistedCrossedProduct : Subalgebra ℂ (Module.End ℂ (G →₀ (X → ℂ))) :=
  Algebra.adjoin ℂ (Set.range fun p : (X → ℂ) × G => B.crossedOp p.1 p.2)

instance instRingTwistedCrossedProduct : Ring B.twistedCrossedProduct :=
  Subalgebra.toRing (R := ℂ) (A := Module.End ℂ (G →₀ (X → ℂ))) B.twistedCrossedProduct

structure ExtensionGroup (B : ActionBField G X) where
  unit : X → ℂˣ
  degree : G

instance : Group B.ExtensionGroup :=
  letI : Mul B.ExtensionGroup := ⟨fun p q => ⟨fun x =>
    B.b ((p.degree * q.degree)⁻¹ • x) p.degree q.degree * p.unit x * q.unit (p.degree⁻¹ • x),
    p.degree * q.degree⟩⟩
  letI : One B.ExtensionGroup := ⟨⟨1, 1⟩⟩
  letI : Inv B.ExtensionGroup := ⟨fun p => ⟨fun x =>
    (B.b x p.degree⁻¹ p.degree * p.unit (p.degree • x))⁻¹, p.degree⁻¹⟩⟩
  Group.ofLeftAxioms
    (fun ⟨u, g⟩ ⟨u', g'⟩ ⟨u'', g''⟩ => by
      refine congrArg₂ ExtensionGroup.mk (funext fun x => ?_) (mul_assoc g g' g'')
      change B.b ((g * g' * g'')⁻¹ • x) (g * g') g'' *
          (B.b ((g * g')⁻¹ • x) g g' * u x * u' (g⁻¹ • x)) * u'' ((g * g')⁻¹ • x) =
        B.b ((g * (g' * g''))⁻¹ • x) g (g' * g'') * u x *
          (B.b ((g' * g'')⁻¹ • g⁻¹ • x) g' g'' * u' (g⁻¹ • x) * u'' (g'⁻¹ • g⁻¹ • x))
      set p := (g * g' * g'')⁻¹ • x
      have h₁ : (g * g')⁻¹ • x = g'' • p := by simp only [p, smul_smul]; group
      have h₂ : (g * (g' * g''))⁻¹ • x = p := by rw [← mul_assoc]
      have h₃ : (g' * g'')⁻¹ • g⁻¹ • x = p := by simp only [p, smul_smul]; group
      have h₄ : g'⁻¹ • g⁻¹ • x = (g * g')⁻¹ • x := by rw [smul_smul, mul_inv_rev]
      rw [h₂, h₃, h₄, h₁]
      have key := congrArg Units.val (B.cocycle p g'' g' g)
      simp only [Units.val_mul] at key
      ext
      simp only [Units.val_mul]
      linear_combination (u x * u' (g⁻¹ • x) * u'' (g'' • p) : ℂ) * key)
    (fun ⟨u, g⟩ => by
      refine congrArg₂ ExtensionGroup.mk (funext fun x => ?_) (one_mul g)
      change B.b ((1 * g)⁻¹ • x) 1 g * 1 * u (1⁻¹ • x) = u x
      rw [B.one_left, inv_one, one_smul, one_mul, one_mul])
    (fun ⟨u, g⟩ => by
      refine congrArg₂ ExtensionGroup.mk (funext fun x => ?_) (inv_mul_cancel g)
      change B.b ((g⁻¹ * g)⁻¹ • x) g⁻¹ g * (B.b x g⁻¹ g * u (g • x))⁻¹ * u (g⁻¹⁻¹ • x) = 1
      rw [inv_mul_cancel, inv_one, one_smul, inv_inv, mul_inv_rev, mul_comm (u (g • x))⁻¹,
        ← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel])

def extension : GroupExtension (X → ℂˣ) B.ExtensionGroup G where
  inl :=
    { toFun := fun u => ⟨u, 1⟩
      map_one' := rfl
      map_mul' := fun u u' => congrArg₂ ExtensionGroup.mk (funext fun x => by
        change u x * u' x = B.b ((1 * 1)⁻¹ • x) 1 1 * u x * u' (1⁻¹ • x)
        rw [B.one_left, inv_one, one_smul, one_mul]) (mul_one 1).symm }
  rightHom :=
    { toFun := ExtensionGroup.degree
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  inl_injective := fun _ _ h => congrArg ExtensionGroup.unit h
  range_inl_eq_ker_rightHom := by
    ext ⟨u, g⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · rintro ⟨_, h⟩
      exact (congrArg ExtensionGroup.degree h).symm
    · intro (h : g = 1)
      exact ⟨u, h ▸ rfl⟩
  rightHom_surjective := fun g => ⟨⟨1, g⟩, rfl⟩

open scoped Classical in
def littleLoopPiece (g : G) : Submodule ℂ (Module.End ℂ (G →₀ (X → ℂ))) :=
  Submodule.span ℂ {T | ∃ x, g • x = x ∧ T = B.crossedOp (Pi.single x 1) g}

def littleLoops [Finite X] : Subalgebra ℂ (Module.End ℂ (G →₀ (X → ℂ))) :=
  Algebra.adjoin ℂ (⋃ g, (B.littleLoopPiece g : Set (Module.End ℂ (G →₀ (X → ℂ)))))

instance instRingLittleLoops [Finite X] : Ring B.littleLoops :=
  Subalgebra.toRing (R := ℂ) (A := Module.End ℂ (G →₀ (X → ℂ))) B.littleLoops

def littleLoopTrace (θ : (X → ℂ) →ₗ[ℂ] ℂ) : Module.End ℂ (G →₀ (X → ℂ)) →ₗ[ℂ] ℂ :=
  θ ∘ₗ Finsupp.lapply 1 ∘ₗ LinearMap.applyₗ (Finsupp.single 1 1)


private theorem crossedOp_apply_single (f : X → ℂ) (g h : G) (f' : X → ℂ) :
    B.crossedOp f g (Finsupp.single h f') =
      Finsupp.single (g * h) (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ) * f x * f' (g⁻¹ • x)) := by
  rw [crossedOp, Finsupp.lsum_single]; rfl


private theorem crossedOp_mul_crossedOp (f f' : X → ℂ) (g h : G) :
    B.crossedOp f g * B.crossedOp f' h =
      B.crossedOp (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ) * f x * f' (g⁻¹ • x)) (g * h) := by
  refine Finsupp.lhom_ext fun k φ => ?_
  rw [Module.End.mul_apply, crossedOp_apply_single, crossedOp_apply_single,
    crossedOp_apply_single, ← mul_assoc]
  congr 1
  funext x
  set p := (g * h * k)⁻¹ • x
  have h₁ : (g * h)⁻¹ • x = k • p := by simp only [p, smul_smul]; group
  have h₃ : (h * k)⁻¹ • g⁻¹ • x = p := by simp only [p, smul_smul]; group
  have h₄ : h⁻¹ • g⁻¹ • x = (g * h)⁻¹ • x := by rw [smul_smul, mul_inv_rev]
  rw [h₃, h₄, h₁]
  have key := congrArg Units.val (B.cocycle p k h g)
  simp only [Units.val_mul] at key
  linear_combination (-(f x * f' (g⁻¹ • x) * φ (k • p))) * key

private theorem crossedOp_smul (c : ℂ) (f : X → ℂ) (g : G) :
    B.crossedOp (c • f) g = c • B.crossedOp f g := by
  refine Finsupp.lhom_ext fun h φ => ?_
  rw [LinearMap.smul_apply, crossedOp_apply_single, crossedOp_apply_single, Finsupp.smul_single]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem crossedOp_one_one : B.crossedOp 1 1 = 1 := by
  refine Finsupp.lhom_ext fun h φ => ?_
  rw [crossedOp_apply_single, one_mul, Module.End.one_apply]
  congr 1
  funext x
  simp only [B.one_left, Units.val_one, one_mul, Pi.one_apply, inv_one, one_smul]


def unitOp (g : G) : (Module.End ℂ (G →₀ (X → ℂ)))ˣ where
  val := B.crossedOp 1 g
  inv := B.crossedOp (fun x => ((B.b x g⁻¹ g)⁻¹ : ℂˣ)) g⁻¹
  val_inv := by
    rw [crossedOp_mul_crossedOp, mul_inv_cancel, ← crossedOp_one_one B]
    congr 1
    funext x
    have hb := B.cocycle (g⁻¹ • x) g g⁻¹ g
    rw [mul_inv_cancel, inv_mul_cancel, B.one_left, B.one_right, mul_one, one_mul,
      smul_inv_smul] at hb
    simp only [Pi.one_apply, inv_one, one_smul, mul_one]
    rw [hb, Units.mul_inv]
  inv_val := by
    rw [crossedOp_mul_crossedOp, inv_mul_cancel, ← crossedOp_one_one B]
    congr 1
    funext x
    simp only [Pi.one_apply, inv_one, one_smul, mul_one, Units.mul_inv]



@[simp]
theorem coe_unitOp (g : G) : (B.unitOp g : Module.End ℂ (G →₀ (X → ℂ))) = B.crossedOp 1 g :=
  rfl


private theorem unitOp_one : B.unitOp 1 = 1 :=
  Units.ext B.crossedOp_one_one

private theorem unitOp_mul_unitOp (g h : G) :
    (B.unitOp g : Module.End ℂ (G →₀ (X → ℂ))) * B.unitOp h =
      B.crossedOp (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ)) 1 * B.unitOp (g * h) := by
  rw [coe_unitOp, coe_unitOp, coe_unitOp, crossedOp_mul_crossedOp,
    crossedOp_mul_crossedOp, one_mul]
  congr 1
  funext x
  rw [B.one_left, inv_one, one_smul]
  simp only [Pi.one_apply, Units.val_one, mul_one, one_mul]


def conjUnitOp (g : G) :
    Module.End ℂ (G →₀ (X → ℂ)) ≃ₐ[ℂ] Module.End ℂ (G →₀ (X → ℂ)) where
  toFun a := B.unitOp g * a * ↑(B.unitOp g)⁻¹
  invFun a := ↑(B.unitOp g)⁻¹ * a * B.unitOp g
  left_inv a := by
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  right_inv a := by
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  map_mul' a c := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_add' a c := by
    simp only [mul_add, add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      Units.mul_inv]



@[simp]
theorem conjUnitOp_apply (g : G) (a : Module.End ℂ (G →₀ (X → ℂ))) :
    B.conjUnitOp g a = B.unitOp g * a * ↑(B.unitOp g)⁻¹ :=
  rfl

section LittleLoopAction

open scoped Classical


private theorem crossedOp_mem_littleLoopPiece {φ : X → ℂ} {k : G} (z : X) (hz : k • z = z)
    (hφ : ∀ y, y ≠ z → φ y = 0) : B.crossedOp φ k ∈ B.littleLoopPiece k := by
  have : φ = φ z • Pi.single z 1 := by
    funext y
    by_cases hy : y = z
    · subst hy; rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [hφ y hy, Pi.smul_apply, Pi.single_eq_of_ne hy, smul_zero]
  rw [this, crossedOp_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, rfl⟩)

private theorem conjUnitOp_mem_littleLoopPiece (g h : G) {T : Module.End ℂ (G →₀ (X → ℂ))}
    (hT : T ∈ B.littleLoopPiece h) : B.conjUnitOp g T ∈ B.littleLoopPiece (g * h * g⁻¹) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨x, hx, rfl⟩ := hT
    rw [conjUnitOp_apply, coe_unitOp, crossedOp_mul_crossedOp]
    change B.crossedOp _ (g * h) * B.crossedOp _ g⁻¹ ∈ _
    rw [crossedOp_mul_crossedOp]
    refine B.crossedOp_mem_littleLoopPiece (g • x) ?_ fun y hy => ?_
    · rw [smul_smul, inv_mul_cancel_right, mul_smul, hx]
    · have hne : g⁻¹ • y ≠ x := fun h => hy (by rw [← h, smul_inv_smul])
      simp only [Pi.single_eq_of_ne hne, mul_zero, zero_mul]
  | zero => rw [map_zero]; exact zero_mem _
  | add S T _ _ hS hT => rw [map_add]; exact add_mem hS hT
  | smul c T _ hT => rw [map_smul]; exact Submodule.smul_mem _ c hT

private theorem crossedOp_one_commute_of_mem_piece {T : Module.End ℂ (G →₀ (X → ℂ))} {h : G}
    (hT : T ∈ B.littleLoopPiece h) (φ : X → ℂ) : B.crossedOp φ 1 * T = T * B.crossedOp φ 1 := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨x, hx, rfl⟩ := hT
    rw [crossedOp_mul_crossedOp, crossedOp_mul_crossedOp, one_mul, mul_one]
    congr 1
    funext y
    rw [B.one_left, B.one_right, inv_one, one_smul]
    by_cases hy : y = x
    · subst hy
      rw [inv_smul_eq_iff.2 hx.symm]
      ring
    · simp only [Pi.single_eq_of_ne hy, mul_zero, zero_mul]
  | zero => rw [mul_zero, zero_mul]
  | add S T _ _ hS hT => rw [mul_add, add_mul, hS, hT]
  | smul c T _ hT => rw [mul_smul_comm, smul_mul_assoc, hT]

variable [Finite X]

private theorem crossedOp_one_commute_of_mem {a : Module.End ℂ (G →₀ (X → ℂ))}
    (ha : a ∈ B.littleLoops) (φ : X → ℂ) : B.crossedOp φ 1 * a = a * B.crossedOp φ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem T hT =>
    obtain ⟨h, hT⟩ := Set.mem_iUnion.1 hT
    exact B.crossedOp_one_commute_of_mem_piece hT φ
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add a c _ _ ha hc => rw [mul_add, add_mul, ha, hc]
  | mul a c _ _ ha hc => rw [← mul_assoc, ha, mul_assoc, hc, mul_assoc]

private theorem conjUnitOp_mem_littleLoops (g : G) {a : Module.End ℂ (G →₀ (X → ℂ))}
    (ha : a ∈ B.littleLoops) : B.conjUnitOp g a ∈ B.littleLoops := by
  induction ha using Algebra.adjoin_induction with
  | mem T hT =>
    obtain ⟨h, hT⟩ := Set.mem_iUnion.1 hT
    exact Algebra.subset_adjoin
      (Set.mem_iUnion.2 ⟨g * h * g⁻¹, B.conjUnitOp_mem_littleLoopPiece g h hT⟩)
  | algebraMap r => rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | mul a c _ _ ha hc => rw [map_mul]; exact mul_mem ha hc

private theorem conjUnitOp_conjUnitOp (g h : G) {a : Module.End ℂ (G →₀ (X → ℂ))}
    (ha : a ∈ B.littleLoops) : B.conjUnitOp g (B.conjUnitOp h a) = B.conjUnitOp (g * h) a := by
  set m : (Module.End ℂ (G →₀ (X → ℂ)))ˣ := B.unitOp g * B.unitOp h * (B.unitOp (g * h))⁻¹
  have hm : (m : Module.End ℂ _) = B.crossedOp (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ)) 1 := by
    rw [Units.val_mul, Units.val_mul, unitOp_mul_unitOp, mul_assoc, Units.mul_inv, mul_one]
  have hgh : B.unitOp g * B.unitOp h = m * B.unitOp (g * h) := by
    rw [inv_mul_cancel_right]
  have hc := B.crossedOp_one_commute_of_mem (B.conjUnitOp_mem_littleLoops (g * h) ha)
    (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ))
  rw [← hm] at hc
  calc B.conjUnitOp g (B.conjUnitOp h a)
      = ↑(B.unitOp g * B.unitOp h) * a * ↑(B.unitOp g * B.unitOp h)⁻¹ := by
        simp only [conjUnitOp_apply, mul_inv_rev, Units.val_mul, mul_assoc]
    _ = m * B.conjUnitOp (g * h) a * ↑m⁻¹ := by
        rw [hgh, conjUnitOp_apply]
        simp only [mul_inv_rev, Units.val_mul, mul_assoc]
    _ = B.conjUnitOp (g * h) a := by
        rw [hc, mul_assoc, Units.mul_inv, mul_one]

private theorem map_conjUnitOp_littleLoops (g : G) :
    B.littleLoops.map (B.conjUnitOp g : Module.End ℂ _ →ₐ[ℂ] Module.End ℂ _) = B.littleLoops := by
  refine le_antisymm (Subalgebra.map_le.2 fun a ha => B.conjUnitOp_mem_littleLoops g ha)
    fun a ha => Subalgebra.mem_map.2 ⟨_, B.conjUnitOp_mem_littleLoops g⁻¹ ha, ?_⟩
  change B.conjUnitOp g (B.conjUnitOp g⁻¹ a) = a
  rw [B.conjUnitOp_conjUnitOp g g⁻¹ ha, mul_inv_cancel, conjUnitOp_apply, unitOp_one]
  simp only [Units.val_one, inv_one, one_mul, mul_one]


def littleLoopAction : G →* B.littleLoops ≃ₐ[ℂ] B.littleLoops where
  toFun g := ((B.conjUnitOp g).subalgebraMap B.littleLoops).trans
    (Subalgebra.equivOfEq _ _ (B.map_conjUnitOp_littleLoops g))
  map_one' := AlgEquiv.ext fun a => Subtype.ext (by
    change B.conjUnitOp 1 a = a
    rw [conjUnitOp_apply, unitOp_one]
    simp only [Units.val_one, inv_one, one_mul, mul_one])
  map_mul' g h := AlgEquiv.ext fun a => Subtype.ext
    (B.conjUnitOp_conjUnitOp g h a.2).symm



@[simp]
theorem coe_littleLoopAction (g : G) (a : B.littleLoops) :
    (B.littleLoopAction g a : Module.End ℂ (G →₀ (X → ℂ))) =
      B.unitOp g * a * ↑(B.unitOp g)⁻¹ :=
  rfl

end LittleLoopAction

end ActionBField

structure ActionBField.TuraevAlgebraData (G : Type*) [Group G] where
  carrier : Type u
  [isRing : Ring carrier]
  [isAlgebra : Algebra ℂ carrier]
  grading : G → Submodule ℂ carrier
  form : LinearMap.BilinForm ℂ carrier
  action : G →* carrier ≃ₐ[ℂ] carrier

attribute [instance] ActionBField.TuraevAlgebraData.isRing ActionBField.TuraevAlgebraData.isAlgebra

namespace ActionBField

variable {G X : Type*} [Group G] [MulAction G X] (B : ActionBField G X)

def turaevAlgebra [Finite X] (θ : (X → ℂ) →ₗ[ℂ] ℂ) : TuraevAlgebraData G where
  carrier := B.littleLoops
  grading g := (B.littleLoopPiece g).comap B.littleLoops.val.toLinearMap
  form := (LinearMap.mul ℂ B.littleLoops).compr₂
    (littleLoopTrace θ ∘ₗ B.littleLoops.val.toLinearMap)
  action := B.littleLoopAction

structure TwistedBundle [Finite G] where
  V : ModuleCat.{u} ℂ
  finite : Module.Finite ℂ V
  ρ : B.twistedCrossedProduct →ₐ[ℂ] Module.End ℂ V

end ActionBField
