import Canon.AlgebraicTopology.TQFT.Equivariant.BField
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

open CategoryTheory

noncomputable section

open scoped Classical

/-- The trivial B-field: every line is `ℂ`, every product is `ℂ ⊗ ℂ ≅ ℂ`. -/
def trivialBField (C : Type*) [Category C] : BField.{0} C where
  line _ := ModuleCat.of ℂ ℂ
  finrank_line _ := Module.finrank_self ℂ
  mul _ _ _ _ := TensorProduct.lid ℂ ℂ
  mul_assoc _ _ _ _ _ _ _ _ _ _ x y z := by
    simp only [TensorProduct.lid_tmul, smul_eq_mul]; ring

/-- The trivial cocycle `b ≡ 1`. -/
def oneBField (G X : Type*) [Group G] [MulAction G X] : ActionBField G X where
  b _ _ _ := 1
  cocycle _ _ _ _ := rfl
  one_left _ _ := rfl
  one_right _ _ := rfl

/-- `1 ≠ -1` in `ℤˣ`. -/
private theorem one_ne_neg_one_units : (1 : ℤˣ) ≠ -1 := by decide

/-- The sign cocycle of `ℤˣ` acting on a point: `b(-1, -1) = -1`, `b = 1` otherwise. -/
def signBField : ActionBField ℤˣ Unit where
  b _ g h := if g = -1 ∧ h = -1 then -1 else 1
  cocycle _ g₁ g₂ g₃ := by
    rcases Int.units_eq_one_or g₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or g₂ with rfl | rfl <;>
      rcases Int.units_eq_one_or g₃ with rfl | rfl <;>
      simp only [one_ne_neg_one_units, mul_one, mul_neg, neg_neg, and_self, and_true, and_false,
        ↓reduceIte]
  one_left _ g := by simp only [one_ne_neg_one_units, false_and, ↓reduceIte]
  one_right _ g := by simp only [one_ne_neg_one_units, and_false, ↓reduceIte]

/-- The identity morphism of `n` in the discrete category on `ℕ`. -/
def discreteId (n : ℕ) : Σ x y : Discrete ℕ, x ⟶ y := ⟨⟨n⟩, ⟨n⟩, 𝟙 _⟩

variable {G X : Type*} [Group G] [MulAction G X]

/-- On basis elements, `(f ⊗ g)(f' ⊗ h) = (x ↦ b_{(gh)⁻¹x}(g, h) f(x) f'(g⁻¹x)) ⊗ gh`, the product
(7.12). -/
theorem ActionBField.crossedOp_single (B : ActionBField G X) (f : X → ℂ) (g h : G) (f' : X → ℂ) :
    B.crossedOp f g (Finsupp.single h f') =
      Finsupp.single (g * h) (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ) * f x * f' (g⁻¹ • x)) := by
  rw [ActionBField.crossedOp, Finsupp.lsum_single]; rfl

/-- The product of two generators, (7.12): `(f ⊗ g)(f' ⊗ h) = α_{gh}(b(g, h)) f α_g(f') ⊗ gh`. -/
private lemma ActionBField.crossedOp_mul_crossedOp (B : ActionBField G X) (f f' : X → ℂ)
    (g h : G) : B.crossedOp f g * B.crossedOp f' h =
      B.crossedOp (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ) * f x * f' (g⁻¹ • x)) (g * h) := by
  refine Finsupp.lhom_ext fun k φ => ?_
  rw [Module.End.mul_apply, ActionBField.crossedOp_single, ActionBField.crossedOp_single,
    ActionBField.crossedOp_single, ← mul_assoc]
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

/-- `f ↦ f ⊗ g` is linear: `(c f) ⊗ g = c (f ⊗ g)`. -/
private lemma ActionBField.crossedOp_smul (B : ActionBField G X) (c : ℂ) (f : X → ℂ) (g : G) :
    B.crossedOp (c • f) g = c • B.crossedOp f g := by
  refine Finsupp.lhom_ext fun h φ => ?_
  rw [LinearMap.smul_apply, ActionBField.crossedOp_single, ActionBField.crossedOp_single,
    Finsupp.smul_single]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `1 ⊗ 1` is the identity operator (`b` is normalised). -/
private lemma ActionBField.crossedOp_one_one (B : ActionBField G X) : B.crossedOp 1 1 = 1 := by
  refine Finsupp.lhom_ext fun h φ => ?_
  rw [ActionBField.crossedOp_single, one_mul, Module.End.one_apply]
  congr 1
  funext x
  simp only [B.one_left, Units.val_one, one_mul, Pi.one_apply, inv_one, one_smul]

private lemma smul_unit (g : ℤˣ) (x : Unit) : g • x = x := rfl

/-- The category algebra of the discrete category on `ℕ` (infinitely many objects) has no unit:
the identity operator is not in `A(C)`. -/
theorem categoryAlgebra_discrete_one_not_mem :
    (1 : Module.End ℚ ((Σ x y : Discrete ℕ, x ⟶ y) →₀ ℚ)) ∉ categoryAlgebra ℚ (Discrete ℕ) := by
  intro h1
  have key : ∀ T ∈ categoryAlgebra ℚ (Discrete ℕ), ∃ N : ℕ, ∀ n, N ≤ n →
      T (Finsupp.single (discreteId n) 1) = 0 := by
    intro T hT
    induction hT using NonUnitalAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      refine ⟨m.1.as + 1, fun n hn => ?_⟩
      have hne : ¬ (discreteId n).2.1 = m.1 := by
        intro h; have := congrArg Discrete.as h; change n = m.1.as at this; omega
      rw [pathAlgebraOp, Finsupp.lsum_single, dif_neg hne, LinearMap.zero_apply]
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx; obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, fun n hn => by
        rw [LinearMap.add_apply, hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn),
          add_zero]⟩
    | zero => exact ⟨0, fun n _ => LinearMap.zero_apply _⟩
    | mul x y _ _ _ hy =>
      obtain ⟨M, hM⟩ := hy
      exact ⟨M, fun n hn => by rw [Module.End.mul_apply, hM n hn, map_zero]⟩
    | smul r x _ hx =>
      obtain ⟨N, hN⟩ := hx
      exact ⟨N, fun n hn => by rw [LinearMap.smul_apply, hN n hn, smul_zero]⟩
  obtain ⟨N, hN⟩ := key 1 h1
  have := hN N le_rfl
  rw [Module.End.one_apply, Finsupp.single_eq_zero] at this
  exact one_ne_zero this

/-- For a finite category the category algebra lies in Teleman's path algebra. -/
theorem categoryAlgebra_le_pathAlgebra (K C : Type*) [CommRing K] [SmallCategory C]
    [FinCategory C] : categoryAlgebra K C ≤ (pathAlgebra K C).toNonUnitalSubalgebra :=
  NonUnitalAlgebra.adjoin_le fun _ ⟨m, hm⟩ => hm ▸ (Subalgebra.mem_toNonUnitalSubalgebra).2
    (Algebra.subset_adjoin ⟨m, rfl⟩)

/-- Every line of a B-field is non-zero. -/
theorem BField.nontrivial_line {C : Type*} [Category C] (B : BField.{0} C)
    (f : Σ x y : C, x ⟶ y) : Nontrivial (B.line f) :=
  Module.nontrivial_of_finrank_eq_succ (B.finrank_line f)

/-- Every category carries a B-field (the trivial one). -/
theorem BField.nonempty (C : Type*) [Category C] : Nonempty (BField.{0} C) :=
  ⟨trivialBField C⟩

/-- On the terminal category (one object, one morphism `m`) every B-field is isomorphic to the
trivial one: `L_m ⊗ L_m ≅ L_m` makes the line `L_m` a copy of the algebra `ℂ`. -/
theorem BField.nonempty_iso_trivialBField_punit (B : BField.{0} (Discrete PUnit.{1})) :
    Nonempty (B.Iso (trivialBField (Discrete PUnit.{1}))) := by
  let m : Σ x y : Discrete PUnit.{1}, x ⟶ y := ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩
  have hm : IsComposite m m m := ⟨rfl, rfl⟩
  have : Module.Finite ℂ (B.line m) := Module.finite_of_finrank_eq_succ (B.finrank_line m)
  let ψ : B.line m ≃ₗ[ℂ] ℂ := (Module.finBasisOfFinrankEq ℂ _ (B.finrank_line m)).equivFun.trans
    (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  have hx : ∀ x : B.line m, x = ψ x • ψ.symm 1 := fun x => by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have hmul : ∀ x y : B.line m, B.mul m m m hm (x ⊗ₜ y) =
      (ψ x * ψ y) • B.mul m m m hm (ψ.symm 1 ⊗ₜ ψ.symm 1) := fun x y => by
    conv_lhs => rw [hx x, hx y]
    rw [TensorProduct.smul_tmul_smul, map_smul]
  set c := ψ (B.mul m m m hm (ψ.symm 1 ⊗ₜ ψ.symm 1))
  have hc : c ≠ 0 := by
    intro hc0
    have h0 : B.mul m m m hm (ψ.symm 1 ⊗ₜ ψ.symm 1) = 0 := ψ.injective (hc0.trans (map_zero ψ).symm)
    have hall : ∀ t, B.mul m m m hm t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul x y => rw [hmul, h0, smul_zero]
      | add s t hs ht => rw [map_add, hs, ht, add_zero]
    have h1 := hall ((B.mul m m m hm).symm (ψ.symm 1))
    rw [LinearEquiv.apply_symm_apply] at h1
    exact one_ne_zero (ψ.symm.injective (h1.trans (map_zero ψ.symm).symm))
  let φ : B.line m ≃ₗ[ℂ] ℂ := ψ.trans (LinearEquiv.smulOfNeZero ℂ ℂ c hc)
  refine ⟨⟨fun _ => φ, fun a b d h x y => ?_⟩⟩
  change c • ψ (B.mul m m m hm (x ⊗ₜ y)) = TensorProduct.lid ℂ ℂ ((c • ψ x) ⊗ₜ (c • ψ y))
  rw [hmul, map_smul, TensorProduct.lid_tmul]
  simp only [smul_eq_mul]
  ring

/-- Consequence of the cocycle law and normalisation: `b_{gx}(g, g⁻¹) = b_x(g⁻¹, g)`. -/
theorem ActionBField.b_smul_inv (B : ActionBField G X) (x : X) (g : G) :
    B.b (g • x) g g⁻¹ = B.b x g⁻¹ g := by
  have := B.cocycle x g g⁻¹ g
  rwa [mul_inv_cancel, inv_mul_cancel, B.one_left, B.one_right, mul_one, one_mul] at this

/-- For `b ≡ 1` the B-field on `X//G` is the trivial one: the identity of the lines `ℂ` is an
isomorphism `(oneBField G X).toBField ≅ trivialBField (X//G)`. -/
theorem oneBField_toBField_iso :
    Nonempty ((oneBField G X).toBField.Iso (trivialBField (ActionCategory G X))) := by
  refine ⟨⟨fun _ => LinearEquiv.refl ℂ ℂ, fun _ _ _ _ x y => ?_⟩⟩
  exact one_smul ℂˣ (TensorProduct.lid ℂ ℂ (x ⊗ₜ y))

section IsoProducts

/-- An isomorphism of the trivial B-field on the terminal category with itself is the identity
on the line of the only morphism: its value `c` at `1` satisfies `c = c * c`, because it is
compatible with the products, and `c ≠ 0`. -/
theorem trivialBField_punit_iso_app_one
    (e : (trivialBField (Discrete PUnit.{1})).Iso (trivialBField (Discrete PUnit.{1}))) :
    (e.app ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩ (1 : ℂ) : ℂ) = (1 : ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (e.app ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩ (1 : ℂ) : ℂ) = c := ⟨_, rfl⟩
  have h : (e.app ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩ ((1 : ℂ) • (1 : ℂ)) : ℂ) = c • c := by
    rw [← hc]
    exact e.map_mul ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩ ⟨rfl, rfl⟩ (1 : ℂ) (1 : ℂ)
  have h0 : c ≠ 0 := fun h0 =>
    one_ne_zero (α := ℂ)
      ((e.app ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩).injective ((hc.trans h0).trans (map_zero _).symm))
  rw [smul_eq_mul, mul_one, hc, smul_eq_mul] at h
  rw [hc]
  exact (mul_right_cancel₀ h0 ((one_mul c).trans h)).symm

end IsoProducts

/-- The constant cocycle `b ≡ -1` (a cocycle, not normalised) is not a B-field in coordinates. -/
theorem ActionBField.not_const_neg_one :
    ¬ ∃ B : ActionBField ℤˣ Unit, ∀ x g h, B.b x g h = -1 := by
  rintro ⟨B, hB⟩
  have h := B.one_left () 1
  rw [hB] at h
  have := congrArg Units.val h
  norm_num at this

/-- For the trivial B-field, `ℓ_a = 1` acts on the basis like `ε_a` in `A(C)`:
`ε_a ε_n = ε_{a ∘ n}` if `n` ends where `a` starts, `0` otherwise. -/
theorem trivialBField_leftMul_single {C : Type*} [Category C] (a n : Σ x y : C, x ⟶ y) :
    (trivialBField C).leftMul a (1 : ℂ) (DFinsupp.single n (1 : ℂ)) =
      if h : n.2.1 = a.1 then DFinsupp.single ⟨n.1, a.2.1, n.2.2 ≫ eqToHom h ≫ a.2.2⟩ (1 : ℂ)
      else 0 := by
  refine (DFinsupp.lsum_single (S := ℕ) _ _ _).trans ?_
  split_ifs with h
  · exact congrArg (DFinsupp.single _)
      ((TensorProduct.lid_tmul (1 : ℂ) (1 : ℂ)).trans (one_smul ℂ 1))
  · rfl

/-- The twisted category algebra of the discrete category on `ℕ` has no unit. -/
theorem twistedCategoryAlgebra_discrete_one_not_mem :
    (1 : Module.End ℂ (Π₀ f, (trivialBField (Discrete ℕ)).line f)) ∉
      (trivialBField (Discrete ℕ)).twistedCategoryAlgebra := by
  intro h1
  have key : ∀ T ∈ (trivialBField (Discrete ℕ)).twistedCategoryAlgebra, ∃ N : ℕ, ∀ n, N ≤ n →
      T (DFinsupp.single (discreteId n) (1 : ℂ)) = 0 := by
    intro T hT
    induction hT using NonUnitalAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ℓ, rfl⟩ := hx
      refine ⟨a.1.as + 1, fun n hn => ?_⟩
      have hne : ¬ (discreteId n).2.1 = a.1 := by
        intro h; have := congrArg Discrete.as h; change n = a.1.as at this; omega
      refine (DFinsupp.lsum_single (S := ℕ) _ _ _).trans ?_
      split_ifs
      rfl
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx; obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, fun n hn => by
        rw [LinearMap.add_apply, hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn),
          add_zero]⟩
    | zero => exact ⟨0, fun n _ => LinearMap.zero_apply _⟩
    | mul x y _ _ _ hy =>
      obtain ⟨M, hM⟩ := hy
      exact ⟨M, fun n hn => by rw [Module.End.mul_apply, hM n hn, map_zero]⟩
    | smul r x _ hx =>
      obtain ⟨N, hN⟩ := hx
      exact ⟨N, fun n hn => by rw [LinearMap.smul_apply, hN n hn, smul_zero]⟩
  obtain ⟨N, hN⟩ := key 1 h1
  have := hN N le_rfl
  rw [Module.End.one_apply] at this
  exact one_ne_zero (α := ℂ) (DFinsupp.single_eq_zero.mp this)

/-- In `A(pt) ×_b ℤˣ` for the sign cocycle, `(1 ⊗ σ)² = b(σ, σ) = -1`. -/
theorem signBField_crossedOp_sq :
    signBField.crossedOp 1 (-1) * signBField.crossedOp 1 (-1) = -1 := by
  apply Finsupp.lhom_ext
  intro h f'
  rw [Module.End.mul_apply, ActionBField.crossedOp_single, ActionBField.crossedOp_single,
    LinearMap.neg_apply,
    Module.End.one_apply, ← Finsupp.single_neg]
  simp only [smul_unit]
  rcases Int.units_eq_one_or h with rfl | rfl <;> congr 1 <;>
    first | decide | (funext x; simp only [signBField, one_ne_neg_one_units, mul_one, mul_neg,
      neg_neg, and_self, and_false, ↓reduceIte, Pi.one_apply, Pi.neg_apply, Units.val_neg,
      Units.val_one, neg_mul, one_mul])

/-- For `b ≡ 1` the product is that of the untwisted crossed product `A(X) × G`:
`(f ⊗ g)(f' ⊗ g') = f α_g(f') ⊗ gg'` with `α_g(f')(x) = f'(g⁻¹x)`. -/
theorem oneBField_crossedOp_mul (f f' : X → ℂ) (g g' : G) :
    (oneBField G X).crossedOp f g * (oneBField G X).crossedOp f' g' =
      (oneBField G X).crossedOp (f * fun x => f' (g⁻¹ • x)) (g * g') := by
  apply Finsupp.lhom_ext
  intro h f''
  rw [Module.End.mul_apply, ActionBField.crossedOp_single, ActionBField.crossedOp_single,
    ActionBField.crossedOp_single, mul_assoc]
  congr 1; funext x
  simp only [oneBField, Units.val_one, one_mul, Pi.mul_apply, mul_inv_rev, mul_smul]
  ring

/-- Every `u ⊗ g` with `u : X → ℂˣ` (not only constant `u`) is `inl u · (1 ⊗ g)`: the kernel
`A(X)ˣ` times the lift of `g`. -/
theorem ActionBField.extension_inl_mul_lift (B : ActionBField G X) (u : X → ℂˣ) (g : G) :
    B.extension.inl u * (⟨1, g⟩ : B.ExtensionGroup) = ⟨u, g⟩ := by
  refine congrArg₂ ActionBField.ExtensionGroup.mk (funext fun x => ?_) (one_mul g)
  change B.b ((1 * g)⁻¹ • x) 1 g * u x * 1 = u x
  rw [B.one_left, one_mul, mul_one]

/-- The quotient map sends `u ⊗ g` to `g`; the kernel part `inl u` is sent to `1`. -/
theorem ActionBField.extension_rightHom_inl_mul (B : ActionBField G X) (u : X → ℂˣ) (g : G) :
    B.extension.rightHom (B.extension.inl u * ⟨1, g⟩) = g := by
  rw [map_mul]
  exact one_mul g

/-- For the sign cocycle, the lift `1 ⊗ σ` of `σ` squares to `-1 ∈ A(pt)ˣ` (the extension
`ℤ/4 → ℤ/2`, not the split one). -/
theorem signBField_extension_sq :
    signBField.extension.rightHom ⟨1, -1⟩ = -1 ∧
      (⟨1, -1⟩ * ⟨1, -1⟩ : signBField.ExtensionGroup) = signBField.extension.inl (fun _ => -1) := by
  refine ⟨rfl, congrArg₂ ActionBField.ExtensionGroup.mk (funext fun x => ?_) ?_⟩
  · change signBField.b _ (-1) (-1) * 1 * 1 = -1
    simp only [signBField, and_self, ↓reduceIte, mul_one]
  · decide

/-- For the free action of `ℤˣ` on itself, there are no little loops in degree `σ = -1`. -/
theorem ActionBField.littleLoopPiece_free (B : ActionBField ℤˣ ℤˣ) :
    B.littleLoopPiece (-1) = ⊥ := by
  rw [ActionBField.littleLoopPiece, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, -⟩
  have h : (-1 : ℤˣ) = 1 := mul_right_cancel (hx.trans (one_mul x).symm)
  exact absurd h (by decide)

/-- For a point fixed by all of `G`, `C_g = ℂ · (1 ⊗ g)`, the degree-`g` part of `ℂ^b[G]`. -/
theorem ActionBField.littleLoopPiece_point (B : ActionBField G Unit) (g : G) :
    B.littleLoopPiece g = Submodule.span ℂ {B.crossedOp 1 g} := by
  rw [ActionBField.littleLoopPiece]
  congr 1
  ext T
  constructor
  · rintro ⟨x, -, rfl⟩
    show B.crossedOp _ g = B.crossedOp 1 g
    congr 1; funext y; cases x; cases y
    simp only [Pi.single_eq_same, Pi.one_apply]
  · intro hT
    have hT' : T = B.crossedOp 1 g := hT
    refine ⟨(), rfl, hT'.trans ?_⟩
    congr 1; funext y; cases y
    simp only [Pi.single_eq_same, Pi.one_apply]

/-- The trace vanishes off degree `1`: `θ(ℓ_{g, x}) = δ_{g, 1} θ(ε_x)`. -/
theorem ActionBField.littleLoopTrace_crossedOp (B : ActionBField G X) (θ : (X → ℂ) →ₗ[ℂ] ℂ)
    (x : X) (g : G) : ActionBField.littleLoopTrace θ (B.crossedOp (Pi.single x 1) g) =
      if g = 1 then θ (Pi.single x 1) else 0 := by
  have h : ActionBField.littleLoopTrace θ (B.crossedOp (Pi.single x 1) g) =
      θ (B.crossedOp (Pi.single x 1) g (Finsupp.single 1 1) 1) := rfl
  rw [h, ActionBField.crossedOp_single, mul_one, Finsupp.single_apply]
  split_ifs with hg
  · subst hg; congr 1; funext y
    simp only [B.one_left, Units.val_one, one_mul, Pi.one_apply, mul_one]
  · exact map_zero θ

private lemma oneBField_mul_one (g g' : G) :
    (oneBField G X).crossedOp 1 g * (oneBField G X).crossedOp 1 g' =
      (oneBField G X).crossedOp 1 (g * g') := by
  rw [oneBField_crossedOp_mul]; congr 1; funext x
  simp only [Pi.mul_apply, Pi.one_apply, mul_one]

/-- For `b ≡ 1`, `U_g (χ_x ⊗ h) U_g⁻¹ = χ_{gx} ⊗ ghg⁻¹`. -/
private lemma oneBField_conj_single (g h : G) (x : X) :
    (oneBField G X).crossedOp 1 g * (oneBField G X).crossedOp (Pi.single x 1) h *
      (oneBField G X).crossedOp 1 g⁻¹ = (oneBField G X).crossedOp (Pi.single (g • x) 1)
        (g * h * g⁻¹) := by
  rw [oneBField_crossedOp_mul, oneBField_crossedOp_mul]
  congr 1
  funext y
  simp only [Pi.mul_apply, Pi.one_apply, one_mul, mul_one, Pi.single_apply, inv_smul_eq_iff]

/-- On a point, `U_g U_h = b(g, h) U_{gh}`: `(1 ⊗ g)(1 ⊗ h) = b(g, h) ⊗ gh`. -/
private lemma crossedOp_one_mul_point (B : ActionBField G Unit) (g h : G) :
    B.crossedOp 1 g * B.crossedOp 1 h = B.crossedOp (fun _ => B.b () g h) (g * h) := by
  apply Finsupp.lhom_ext
  intro k f'
  rw [Module.End.mul_apply, ActionBField.crossedOp_single, ActionBField.crossedOp_single,
    ActionBField.crossedOp_single]
  congr 1
  · exact (mul_assoc g h k).symm
  funext x
  have key := congrArg Units.val (B.cocycle () k h g)
  simp only [Units.val_mul] at key
  change (B.b () g (h * k) : ℂ) * 1 * ((B.b () h k : ℂ) * 1 * f' ()) =
    (B.b () (g * h) k : ℂ) * (B.b () g h : ℂ) * f' ()
  linear_combination (-f' ()) * key

/-- Formula (7.15)-(7.16) on a point: `α_{g₁}(U_{g₂}) = z(g₂, g₁) U_{g₁g₂g₁⁻¹}` with
`z(g₂, g₁) = b(g₁, g₂) b(g₁g₂, g₁⁻¹) b(g₁, g₁⁻¹)⁻¹` and `U_g = 1 ⊗ g`. -/
theorem ActionBField.littleLoopAction_point (B : ActionBField G Unit) (g₁ g₂ : G)
    (h : B.crossedOp 1 g₂ ∈ B.littleLoops) :
    (B.littleLoopAction g₁ ⟨_, h⟩ : Module.End ℂ _) =
      B.crossedOp (fun _ => (B.b () g₁ g₂ * B.b () (g₁ * g₂) g₁⁻¹ * (B.b () g₁ g₁⁻¹)⁻¹ : ℂˣ))
        (g₁ * g₂ * g₁⁻¹) := by
  change B.crossedOp 1 g₁ * B.crossedOp 1 g₂ *
    B.crossedOp (fun x => ((B.b x g₁⁻¹ g₁)⁻¹ : ℂˣ)) g₁⁻¹ = _
  rw [ActionBField.crossedOp_mul_crossedOp, ActionBField.crossedOp_mul_crossedOp]
  congr 1
  funext x
  have hs : ∀ (g : G) (y : Unit), g • y = () := fun _ _ => rfl
  have hb := B.b_smul_inv () g₁
  simp only [hs] at hb ⊢
  rw [hb]
  simp only [Pi.one_apply, mul_one, Units.val_mul]
  ring

/-- For `b ≡ 1` the action is conjugation: `α_σ(U_τ) = U_{στσ⁻¹}`, `U_g = 1 ⊗ g`. -/
theorem oneBField_littleLoopAction_crossedOp_one [Finite X] (σ τ : G)
    (hτ : (oneBField G X).crossedOp 1 τ ∈ (oneBField G X).littleLoops) :
    ((oneBField G X).littleLoopAction σ ⟨_, hτ⟩ : Module.End ℂ _) =
      (oneBField G X).crossedOp 1 (σ * τ * σ⁻¹) := by
  change (oneBField G X).crossedOp 1 σ * (oneBField G X).crossedOp 1 τ *
    (oneBField G X).crossedOp 1 σ⁻¹ = _
  rw [oneBField_mul_one, oneBField_mul_one]

/-- For `b ≡ 1` on a finite `G`-set, `α_g(χ_x ⊗ h) = χ_{gx} ⊗ ghg⁻¹`; for the free action of `ℤˣ`
on itself (`C = A(X)`) `α_σ` is the nontrivial translation `χ_x ↦ χ_{σx}`. -/
theorem oneBField_littleLoopAction_single [Finite X] (g h : G) (x : X)
    (hx : (oneBField G X).crossedOp (Pi.single x 1) h ∈ (oneBField G X).littleLoops) :
    ((oneBField G X).littleLoopAction g ⟨_, hx⟩ : Module.End ℂ _) =
      (oneBField G X).crossedOp (Pi.single (g • x) 1) (g * h * g⁻¹) := by
  change (oneBField G X).crossedOp 1 g * (oneBField G X).crossedOp (Pi.single x 1) h *
    (oneBField G X).crossedOp 1 g⁻¹ = _
  exact oneBField_conj_single g h x

/-- For the sign cocycle the little loops `C = ℂ[i]` are commutative and contain `U_σ`, so the
action by conjugation with `U_σ` is trivial. -/
theorem signBField_littleLoopAction : signBField.littleLoopAction = 1 := by
  have hcomm : ∀ g h : ℤˣ,
      signBField.crossedOp 1 h * signBField.crossedOp 1 g =
        signBField.crossedOp 1 g * signBField.crossedOp 1 h := fun g h => by
    rw [crossedOp_one_mul_point, crossedOp_one_mul_point, mul_comm h g]
    have hb : signBField.b () g h = signBField.b () h g := by
      simp only [signBField, and_comm]
    rw [hb]
  have hle : ∀ g, signBField.littleLoops ≤
      Subalgebra.centralizer ℂ {signBField.crossedOp 1 g} := fun g =>
    Algebra.adjoin_le fun T hT => by
      obtain ⟨h, hT⟩ := Set.mem_iUnion.1 hT
      rw [SetLike.mem_coe, ActionBField.littleLoopPiece_point] at hT
      refine (Submodule.span_le (p := (Subalgebra.centralizer ℂ
        {signBField.crossedOp 1 g}).toSubmodule)).2 ?_ hT
      rintro _ rfl _ rfl
      exact hcomm h g
  refine MonoidHom.ext fun g => AlgEquiv.ext fun a => Subtype.ext ?_
  change (signBField.unitOp g : Module.End ℂ (ℤˣ →₀ (Unit → ℂ))) * a * ↑(signBField.unitOp g)⁻¹ = a
  have ha : (signBField.unitOp g : Module.End ℂ (ℤˣ →₀ (Unit → ℂ))) * a = a * signBField.unitOp g :=
    hle g a.2 _ rfl
  rw [ha, mul_assoc, Units.mul_inv, mul_one]

/-- In `T(pt, b, θ)` for the sign cocycle and `θ` the evaluation, `U_σ` lies in degree `σ` and
`η(U_σ, U_σ) = θ(U_σ²) = θ(b(σ, σ)) = -1`. -/
theorem signBField_turaevAlgebra_form (u : signBField.littleLoops)
    (hu : (u : Module.End ℂ (ℤˣ →₀ (Unit → ℂ))) = signBField.crossedOp 1 (-1)) :
    u ∈ (signBField.turaevAlgebra (LinearMap.proj ())).grading (-1) ∧
      (signBField.turaevAlgebra (LinearMap.proj ())).form u u = -1 := by
  constructor
  · change (u : Module.End ℂ (ℤˣ →₀ (Unit → ℂ))) ∈ signBField.littleLoopPiece (-1)
    rw [hu, ActionBField.littleLoopPiece_point]
    exact Submodule.mem_span_singleton_self _
  · change ActionBField.littleLoopTrace (LinearMap.proj ())
      ((u : Module.End ℂ (ℤˣ →₀ (Unit → ℂ))) * (u : Module.End ℂ (ℤˣ →₀ (Unit → ℂ)))) = -1
    rw [hu, signBField_crossedOp_sq]
    change LinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()
      ((-1 : Module.End ℂ (ℤˣ →₀ (Unit → ℂ))) (Finsupp.single 1 1) 1) = -1
    rw [LinearMap.neg_apply, Module.End.one_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
    rfl

/-- In every sign-twisted bundle on a point, `1 ⊗ σ` acts with square the scalar `-1`. -/
theorem signBField_twistedBundle_sq (E : signBField.TwistedBundle.{0}) :
    E.ρ ⟨_, Algebra.subset_adjoin ⟨(1, -1), rfl⟩⟩ * E.ρ ⟨_, Algebra.subset_adjoin ⟨(1, -1), rfl⟩⟩ =
      algebraMap ℂ (Module.End ℂ E.V) (-1) := by
  rw [← map_mul, ← E.ρ.commutes]
  congr 1
  apply Subtype.ext
  show signBField.crossedOp 1 (-1) * signBField.crossedOp 1 (-1) =
    algebraMap ℂ (Module.End ℂ (ℤˣ →₀ (Unit → ℂ))) (-1)
  rw [signBField_crossedOp_sq]
  exact ((map_neg (algebraMap ℂ (Module.End ℂ (ℤˣ →₀ (Unit → ℂ)))) (1 : ℂ)).trans
    (congrArg Neg.neg (map_one (algebraMap ℂ (Module.End ℂ (ℤˣ →₀ (Unit → ℂ))))))).symm

/-- In every twisted bundle, `1 ⊗ 1` acts as the identity (the representation is unital). -/
theorem ActionBField.TwistedBundle.ρ_one_tensor_one [Finite G] {B : ActionBField G X}
    (E : B.TwistedBundle.{0}) : E.ρ ⟨B.crossedOp 1 1, Algebra.subset_adjoin ⟨(1, 1), rfl⟩⟩ = 1 := by
  have : (⟨B.crossedOp 1 1, Algebra.subset_adjoin ⟨(1, 1), rfl⟩⟩ : B.twistedCrossedProduct) = 1 :=
    Subtype.ext B.crossedOp_one_one
  rw [this, map_one]

/-- At `X = pt`: if `b = δc`, `b(g, h) = c(g) c(h) c(gh)⁻¹`, a `b`-twisted bundle on a
point is an ordinary `G`-equivariant bundle on a point, the representation
`g ↦ c(g)⁻¹ ρ(1 ⊗ g)` of `G`. -/
theorem ActionBField.TwistedBundle.exists_representation_of_coboundary [Finite G]
    (B : ActionBField G Unit) (c : G → ℂˣ) (hc : ∀ g h, B.b () g h = c g * c h * (c (g * h))⁻¹)
    (E : B.TwistedBundle.{0}) :
    ∃ ρ' : Representation ℂ G E.V, ∀ g, ρ' g =
      ((c g)⁻¹ : ℂ) • E.ρ ⟨B.crossedOp 1 g, Algebra.subset_adjoin ⟨(1, g), rfl⟩⟩ := by
  have hU : ∀ g h, (⟨B.crossedOp 1 g, Algebra.subset_adjoin ⟨(1, g), rfl⟩⟩ :
      B.twistedCrossedProduct) * ⟨B.crossedOp 1 h, Algebra.subset_adjoin ⟨(1, h), rfl⟩⟩ =
        (B.b () g h : ℂ) • ⟨B.crossedOp 1 (g * h), Algebra.subset_adjoin ⟨(1, g * h), rfl⟩⟩ :=
    fun g h => Subtype.ext (by
      change B.crossedOp 1 g * B.crossedOp 1 h = (B.b () g h : ℂ) • B.crossedOp 1 (g * h)
      rw [crossedOp_one_mul_point, ← ActionBField.crossedOp_smul]
      congr 1
      funext x
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one])
  have hc1 : c 1 = 1 := by
    have := hc 1 1
    rw [B.one_left, mul_one, mul_inv_cancel_right] at this
    exact this.symm
  have h1 : (⟨B.crossedOp 1 1, Algebra.subset_adjoin ⟨(1, 1), rfl⟩⟩ :
      B.twistedCrossedProduct) = 1 := Subtype.ext B.crossedOp_one_one
  refine ⟨{ toFun := fun g => ((c g)⁻¹ : ℂ) • E.ρ ⟨B.crossedOp 1 g,
      Algebra.subset_adjoin ⟨(1, g), rfl⟩⟩, map_one' := ?_, map_mul' := fun g h => ?_ },
    fun g => rfl⟩
  · rw [h1, map_one, hc1, Units.val_one, inv_one, one_smul]
  · rw [smul_mul_smul_comm, ← map_mul, hU, map_smul, smul_smul, hc g h]
    congr 1
    have hg := (c g).ne_zero
    have hh := (c h).ne_zero
    have hgh := (c (g * h)).ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp

/-- Degenerate case `X = ∅`: `A(∅) ×_b G = 0`, so every twisted bundle over `∅` is zero. -/
theorem ActionBField.TwistedBundle.subsingleton_of_isEmpty [Finite G] [IsEmpty X]
    {B : ActionBField G X} (E : B.TwistedBundle.{0}) : Subsingleton E.V := by
  have h : (1 : B.twistedCrossedProduct) = 0 :=
    Subtype.ext (LinearMap.ext fun v => Subsingleton.elim _ _)
  have h' := congrArg E.ρ h
  rw [map_one, map_zero] at h'
  exact subsingleton_of_forall_eq 0 fun v => by
    simpa only [Module.End.one_apply, LinearMap.zero_apply] using LinearMap.congr_fun h' v

/-- `ℤˣ → ℂˣ`, `±1 ↦ ±1`. -/
def bFieldSignHom : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ : ℤ →* ℂ)

/-- `signHom (-1) = -1`. -/
theorem signHom_neg_one : bFieldSignHom (-1) = -1 := Units.map_neg_one (Int.castRingHom ℂ)

/-- The trivial action of the Klein four-group `ℤˣ × ℤˣ` on the two-point set `Bool`. -/
instance kleinTrivialAction : MulAction (ℤˣ × ℤˣ) Bool where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action is trivial. -/
@[simp] theorem klein_smul (g : ℤˣ × ℤˣ) (x : Bool) : g • x = x := rfl

/-- `a = (-1, 1) ∈ K₄`. -/
def kleinA : ℤˣ × ℤˣ := (-1, 1)

/-- `c = (1, -1) ∈ K₄`. -/
def kleinC : ℤˣ × ℤˣ := (1, -1)

/-- `d = a c = (-1, -1) ∈ K₄`. -/
def kleinD : ℤˣ × ℤˣ := (-1, -1)

/-- The cocycle in `ℤˣ`: `b_true(g, h) = (-1)^{g₁ h₂}`, `b_false = 1`. -/
def kleinCocycle (x : Bool) (g h : ℤˣ × ℤˣ) : ℤˣ :=
  if x = true ∧ g.1 = -1 ∧ h.2 = -1 then -1 else 1

/-- The transposed cocycle `b^T_true(g, h) = (-1)^{g₂ h₁}`, `b^T_false = 1`. -/
def kleinCocycleT (x : Bool) (g h : ℤˣ × ℤˣ) : ℤˣ :=
  if x = true ∧ g.2 = -1 ∧ h.1 = -1 then -1 else 1

/-- The 0-cochain `c_true(g) = (-1)^{g₁ g₂}`, `c_false = 1`, with `b^T = b · δc`. -/
def kleinChain (x : Bool) (g : ℤˣ × ℤˣ) : ℤˣ :=
  if x = true ∧ g.1 = -1 ∧ g.2 = -1 then -1 else 1

/-- The cocycle law for `kleinCocycle` (bimultiplicative maps are 2-cocycles). -/
theorem kleinCocycle_cocycle (x : Bool) (g₁ g₂ g₃ : ℤˣ × ℤˣ) :
    kleinCocycle x g₃ g₂ * kleinCocycle x (g₃ * g₂) g₁ =
      kleinCocycle x g₃ (g₂ * g₁) * kleinCocycle x g₂ g₁ := by
  revert x g₁ g₂ g₃; decide

/-- Normalisation of `kleinCocycle` in the left factor. -/
theorem kleinCocycle_one_left (x : Bool) (g : ℤˣ × ℤˣ) : kleinCocycle x 1 g = 1 := by
  revert x g; decide

/-- Normalisation of `kleinCocycle` in the right factor. -/
theorem kleinCocycle_one_right (x : Bool) (g : ℤˣ × ℤˣ) : kleinCocycle x g 1 = 1 := by
  revert x g; decide

/-- The cocycle law for `kleinCocycleT`. -/
theorem kleinCocycleT_cocycle (x : Bool) (g₁ g₂ g₃ : ℤˣ × ℤˣ) :
    kleinCocycleT x g₃ g₂ * kleinCocycleT x (g₃ * g₂) g₁ =
      kleinCocycleT x g₃ (g₂ * g₁) * kleinCocycleT x g₂ g₁ := by
  revert x g₁ g₂ g₃; decide

/-- Normalisation of `kleinCocycleT` in the left factor. -/
theorem kleinCocycleT_one_left (x : Bool) (g : ℤˣ × ℤˣ) : kleinCocycleT x 1 g = 1 := by
  revert x g; decide

/-- Normalisation of `kleinCocycleT` in the right factor. -/
theorem kleinCocycleT_one_right (x : Bool) (g : ℤˣ × ℤˣ) : kleinCocycleT x g 1 = 1 := by
  revert x g; decide

/-- `b^T = b · δc`: `c(g₂ g₁) b(g₂, g₁) = b^T(g₂, g₁) c(g₂) c(g₁)` at every point. -/
theorem kleinChain_coboundary (x : Bool) (g₂ g₁ : ℤˣ × ℤˣ) :
    kleinChain x (g₂ * g₁) * kleinCocycle x g₂ g₁ =
      kleinCocycleT x g₂ g₁ * kleinChain x g₂ * kleinChain x g₁ := by
  revert x g₁ g₂; decide

/-- Model (Moore–Segal (7.11)): the Klein four-group `K₄ = ℤˣ × ℤˣ` acting trivially on `Bool`,
with the non-trivial cocycle `b_true(g, h) = (-1)^{g₁ h₂}` at `true` (the generator of
`H²(K₄; ℂˣ) ≅ ℤ/2`, restricted to the isotropy group `G_true = K₄`) and the trivial cocycle at
`false`; `b_x` depends on `x`. -/
def kleinBField : ActionBField (ℤˣ × ℤˣ) Bool where
  b x g h := bFieldSignHom (kleinCocycle x g h)
  cocycle x g₁ g₂ g₃ := by
    show bFieldSignHom (kleinCocycle x g₃ g₂) * bFieldSignHom (kleinCocycle x (g₃ * g₂) g₁) =
      bFieldSignHom (kleinCocycle x g₃ (g₂ * g₁)) * bFieldSignHom (kleinCocycle x g₂ g₁)
    rw [← map_mul, ← map_mul, kleinCocycle_cocycle]
  one_left x g := by
    show bFieldSignHom (kleinCocycle x 1 g) = 1
    rw [kleinCocycle_one_left, map_one]
  one_right x g := by
    show bFieldSignHom (kleinCocycle x g 1) = 1
    rw [kleinCocycle_one_right, map_one]

/-- The transposed B-field `b^T_true(g, h) = (-1)^{g₂ h₁}`, cohomologous to `kleinBField`. -/
def kleinTBField : ActionBField (ℤˣ × ℤˣ) Bool where
  b x g h := bFieldSignHom (kleinCocycleT x g h)
  cocycle x g₁ g₂ g₃ := by
    show bFieldSignHom (kleinCocycleT x g₃ g₂) * bFieldSignHom (kleinCocycleT x (g₃ * g₂) g₁) =
      bFieldSignHom (kleinCocycleT x g₃ (g₂ * g₁)) * bFieldSignHom (kleinCocycleT x g₂ g₁)
    rw [← map_mul, ← map_mul, kleinCocycleT_cocycle]
  one_left x g := by
    show bFieldSignHom (kleinCocycleT x 1 g) = 1
    rw [kleinCocycleT_one_left, map_one]
  one_right x g := by
    show bFieldSignHom (kleinCocycleT x g 1) = 1
    rw [kleinCocycleT_one_right, map_one]

/-- `b_true(a, c) = -1`. -/
theorem kleinBField_b_true_ac : kleinBField.b true kleinA kleinC = -1 := by
  show bFieldSignHom (kleinCocycle true kleinA kleinC) = -1
  rw [show kleinCocycle true kleinA kleinC = -1 by decide, signHom_neg_one]

/-- `b_true(c, a) = 1`: the cocycle is not symmetric. -/
theorem kleinBField_b_true_ca : kleinBField.b true kleinC kleinA = 1 := by
  show bFieldSignHom (kleinCocycle true kleinC kleinA) = 1
  rw [show kleinCocycle true kleinC kleinA = 1 by decide, map_one]

/-- `b_true(d, d) = -1`: the loop `ℓ_{d, true}` squares to `-1`. -/
theorem kleinBField_b_true_dd : kleinBField.b true kleinD kleinD = -1 := by
  show bFieldSignHom (kleinCocycle true kleinD kleinD) = -1
  rw [show kleinCocycle true kleinD kleinD = -1 by decide, signHom_neg_one]

/-- The cocycle is trivial at the point `false`. -/
theorem kleinBField_b_false (g h : ℤˣ × ℤˣ) : kleinBField.b false g h = 1 := by
  show bFieldSignHom (kleinCocycle false g h) = 1
  rw [show kleinCocycle false g h = 1 from if_neg fun h => Bool.false_ne_true h.1, map_one]

/-- The cocycle at `true` is not a coboundary: the coboundary `δc` of a 1-cochain on an abelian
group is symmetric, but `b_true(a, c) = -1 ≠ 1 = b_true(c, a)`. Hence `kleinBField` is not
isomorphic to the trivial B-field (its class generates `H²(K₄; ℂˣ)`). -/
theorem kleinBField_not_coboundary :
    ¬ ∃ c : ℤˣ × ℤˣ → ℂˣ, ∀ g h, kleinBField.b true g h = c g * c h * (c (g * h))⁻¹ := by
  rintro ⟨c, hc⟩
  have h1 := hc kleinA kleinC
  have h2 := hc kleinC kleinA
  rw [kleinBField_b_true_ac] at h1
  rw [kleinBField_b_true_ca, mul_comm (c kleinC), mul_comm kleinC] at h2
  have h3 : (-1 : ℂˣ) = 1 := h1.trans h2.symm
  have := congrArg Units.val h3
  norm_num at this

/-- Model: the B-field on the action groupoid `Bool//K₄` with the cocycle of `kleinBField`
(Moore–Segal §7.3.1, (7.10)–(7.11)): the lines `L_{g, x} = ℂ` with
`ℓ_{g₂, x} ℓ_{g₁, x} = b_x(g₂, g₁) ℓ_{g₂ g₁, x}`. -/
def kleinGroupoidBField : BField.{0} (ActionCategory (ℤˣ × ℤˣ) Bool) := kleinBField.toBField

/-- The B-field of the transposed cocycle on `Bool//K₄`. -/
def kleinTGroupoidBField : BField.{0} (ActionCategory (ℤˣ × ℤˣ) Bool) := kleinTBField.toBField

/-- A change of basis `ℓ_{g, x} ↦ c_x(g) ℓ'_{g, x}` of the lines by a 1-cochain `c` with
`b' = b · δc`, i.e. `c_x(g₂ g₁) b_x(g₂, g₁) = b'_x(g₂, g₁) c_{g₁ x}(g₂) c_x(g₁)`, is an
isomorphism of B-fields `B.toBField ≅ B'.toBField` on `X//G` (Moore–Segal §7.3.1, on changes
of basis of the lines). -/
def ActionBField.toBFieldIso (B B' : ActionBField G X) (c : X → G → ℂˣ)
    (hc : ∀ x g₂ g₁, c x (g₂ * g₁) * B.b x g₂ g₁ = B'.b x g₂ g₁ * c (g₁ • x) g₂ * c x g₁) :
    B.toBField.Iso B'.toBField where
  app f := LinearEquiv.smulOfUnit (c f.1.back f.2.2.val)
  map_mul := by
    rintro ⟨a₀, a₁, ga⟩ ⟨b₀, b₁, gb⟩ c' ⟨e, rfl⟩ x y
    dsimp only at e ⊢
    subst e
    change ℂ at x y
    have hb : gb.val • b₀.back = b₁.back := gb.2
    have key := congrArg Units.val (hc b₀.back ga.val gb.val)
    rw [hb, Units.val_mul, Units.val_mul, Units.val_mul] at key
    have hv : (gb ≫ eqToHom rfl ≫ ga).val = ga.val * gb.val := by
      simp only [ActionCategory.comp_val, eqToHom_refl, Category.id_comp]
    change (c b₀.back (gb ≫ eqToHom rfl ≫ ga).val : ℂ) *
        ((B.b b₀.back ga.val gb.val : ℂ) * (x * y)) =
      (B'.b b₀.back ga.val gb.val : ℂ) *
        ((c b₁.back ga.val : ℂ) * x * ((c b₀.back gb.val : ℂ) * y))
    rw [hv]
    linear_combination (x * y) * key

/-- Model: the isomorphism `kleinGroupoidBField ≅ kleinTGroupoidBField` given by the 1-cochain
`c_true(g) = (-1)^{g₁ g₂}`, `c_false = 1` (a change of basis of the lines carrying `b` to its
transpose `b^T = b · δc`); it is not the identity: `ℓ_{d, true} ↦ -ℓ_{d, true}`. -/
def kleinIso : kleinGroupoidBField.Iso kleinTGroupoidBField :=
  ActionBField.toBFieldIso kleinBField kleinTBField (fun x g => bFieldSignHom (kleinChain x g))
    fun x g₂ g₁ => by
      show bFieldSignHom (kleinChain x (g₂ * g₁)) * bFieldSignHom (kleinCocycle x g₂ g₁) =
        bFieldSignHom (kleinCocycleT x g₂ g₁) * bFieldSignHom (kleinChain x g₂) * bFieldSignHom (kleinChain x g₁)
      rw [← map_mul, ← map_mul, ← map_mul, kleinChain_coboundary]

/-- `kleinIso` is not the identity: on the line of the loop `(d, true)` it is `-1`. -/
theorem kleinIso_app_d :
    (kleinIso.app ⟨_, _, ActionCategory.homOfPair true kleinD⟩ (1 : ℂ) : ℂ) = (-1 : ℂ) := by
  show ((bFieldSignHom (kleinChain true kleinD) : ℂˣ) : ℂ) * 1 = -1
  rw [show kleinChain true kleinD = -1 by decide, signHom_neg_one, Units.val_neg, Units.val_one,
    mul_one]

/-- Model: the lift `ã = 1 ⊗ a` of `a = (-1, 1)` to the extension `G̃` of `K₄` by `A(Bool)ˣ`
defined by `kleinBField` (Moore–Segal §7.3.1, `1 → A(X)ˣ → G̃ → G → 1`). -/
def kleinLiftA : kleinBField.ExtensionGroup := ⟨1, kleinA⟩

/-- The lift `c̃ = 1 ⊗ c` of `c = (1, -1)`. -/
def kleinLiftC : kleinBField.ExtensionGroup := ⟨1, kleinC⟩

/-- `G̃` is not abelian although `K₄` is: `ã c̃ ≠ c̃ ã` (they differ by the kernel element
`x ↦ b_x(a, c) b_x(c, a)⁻¹`, which is `-1` at the twisted point `true`). -/
theorem kleinLiftA_mul_kleinLiftC_ne : kleinLiftA * kleinLiftC ≠ kleinLiftC * kleinLiftA := by
  intro h
  have h' := congrArg (fun p : kleinBField.ExtensionGroup => p.unit true) h
  change kleinBField.b ((kleinA * kleinC)⁻¹ • true) kleinA kleinC * 1 * 1 =
    kleinBField.b ((kleinC * kleinA)⁻¹ • true) kleinC kleinA * 1 * 1 at h'
  rw [klein_smul, klein_smul, kleinBField_b_true_ac, kleinBField_b_true_ca] at h'
  have := congrArg Units.val h'
  norm_num at this

/-- The quotient map of the extension sends `ã` to `a`. -/
theorem kleinBField_extension_rightHom_liftA : kleinBField.extension.rightHom kleinLiftA = kleinA :=
  rfl

/-- The `K₄`-invariant trace `θ(f) = f(true) + f(false)` on `A(Bool)` (`θ(ε_x) = 1`). -/
def kleinTrace : (Bool → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Bool => ℂ) true +
    LinearMap.proj (R := ℂ) (φ := fun _ : Bool => ℂ) false

/-- Model (Moore–Segal (7.13)–(7.16)): the Turaev algebra `T(Bool, b, θ)` of `kleinBField`: as
the action is trivial every `ℓ_{g, x}` is a little loop, `C = ℂ^{b_true}[K₄] × ℂ[K₄] ≅ M₂(ℂ) × ℂ⁴`,
graded by `C_g = span {ℓ_{g, true}, ℓ_{g, false}}`, with `η(a, c) = θ(ac)` and `α_g = Ad(U_g)`. -/
def kleinTuraev : ActionBField.TuraevAlgebraData (ℤˣ × ℤˣ) :=
  kleinBField.turaevAlgebra kleinTrace

/-- `ℓ_{g, x} = χ_x ⊗ g` lies in `A(Bool) ×_b K₄`. -/
theorem kleinCrossed_mem (x : Bool) (g : ℤˣ × ℤˣ) :
    kleinBField.crossedOp (Pi.single x 1) g ∈ kleinBField.twistedCrossedProduct :=
  Algebra.subset_adjoin ⟨(Pi.single x 1, g), rfl⟩

/-- `ℓ_{g, x} = χ_x ⊗ g` is a little loop (every point is fixed by every `g`). -/
theorem kleinLoop_mem (x : Bool) (g : ℤˣ × ℤˣ) :
    kleinBField.crossedOp (Pi.single x 1) g ∈ kleinBField.littleLoops := by
  refine Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨g, ?_⟩)
  refine Submodule.subset_span ⟨x, rfl, ?_⟩
  congr; exact Subsingleton.elim _ _

/-- `η(ℓ_{d, x}, ℓ_{d, x}) = θ(ℓ_{d, x}²) = θ(b_x(d, d) ε_x) = b_x(d, d)`. -/
theorem kleinTuraev_form_loop (x : Bool) :
    kleinTuraev.form ⟨_, kleinLoop_mem x kleinD⟩ ⟨_, kleinLoop_mem x kleinD⟩ =
      (kleinBField.b x kleinD kleinD : ℂ) := by
  change ActionBField.littleLoopTrace kleinTrace (kleinBField.crossedOp (Pi.single x 1) kleinD *
    kleinBField.crossedOp (Pi.single x 1) kleinD) = _
  rw [ActionBField.crossedOp_mul_crossedOp, show kleinD * kleinD = 1 by decide]
  change kleinTrace (kleinBField.crossedOp _ 1 (Finsupp.single 1 1) 1) = _
  rw [ActionBField.crossedOp_single, one_mul, Finsupp.single_eq_same]
  simp only [kleinTrace, LinearMap.add_apply, LinearMap.proj_apply, klein_smul,
    kleinBField.one_left, Units.val_one, one_mul, Pi.one_apply, mul_one]
  cases x <;> simp

/-- At the twisted point the loop `ℓ_{d, true}` has `η`-square `-1` (`U_d² = b_true(d, d) = -1`,
as in `ℂ^{b}[K₄] ≅ M₂(ℂ)`); at the untwisted point `false` it is `1`. -/
theorem kleinTuraev_form_loop_true :
    kleinTuraev.form ⟨_, kleinLoop_mem true kleinD⟩ ⟨_, kleinLoop_mem true kleinD⟩ = -1 := by
  rw [kleinTuraev_form_loop, kleinBField_b_true_dd, Units.val_neg, Units.val_one]

/-- The same loop at the untwisted point has `η`-square `1`. -/
theorem kleinTuraev_form_loop_false :
    kleinTuraev.form ⟨_, kleinLoop_mem false kleinD⟩ ⟨_, kleinLoop_mem false kleinD⟩ = 1 := by
  rw [kleinTuraev_form_loop, kleinBField_b_false, Units.val_one]

/-- The Pauli relation in `A(Bool) ×_b K₄` at the twisted point:
`ℓ_{a, true} ℓ_{c, true} = -ℓ_{c, true} ℓ_{a, true}` (so `ℂ^{b_true}[K₄] ≅ M₂(ℂ)`, `U_a ↦ σ_z`,
`U_c ↦ σ_x`); at `false` the two loops commute. -/
theorem kleinBField_crossedOp_anticomm :
    kleinBField.crossedOp (Pi.single true 1) kleinA *
        kleinBField.crossedOp (Pi.single true 1) kleinC =
      -(kleinBField.crossedOp (Pi.single true 1) kleinC *
        kleinBField.crossedOp (Pi.single true 1) kleinA) := by
  rw [ActionBField.crossedOp_mul_crossedOp, ActionBField.crossedOp_mul_crossedOp,
    ← neg_one_smul ℂ (kleinBField.crossedOp _ _), ← ActionBField.crossedOp_smul,
    mul_comm kleinC kleinA]
  congr 1
  funext y
  simp only [klein_smul, Pi.smul_apply, smul_eq_mul]
  cases y
  · simp [kleinBField_b_false]
  · rw [kleinBField_b_true_ac, kleinBField_b_true_ca]; simp

/-- Example (Moore–Segal §7.5): the regular `b`-twisted `K₄`-bundle on `Bool`,
`A(Bool) ×_b K₄` acting on itself by left multiplication (`V = K₄ →₀ A(Bool)`,
rank `|K₄| |Bool| = 8`). Its fibre over the twisted point `true` is the regular projective
representation of `K₄` with cocycle `b_true`, two copies of the Pauli representation `ℂ²`;
over `false` it is the regular representation of `K₄`. -/
def kleinRegularBundle : kleinBField.TwistedBundle.{0} where
  V := ModuleCat.of ℂ ((ℤˣ × ℤˣ) →₀ (Bool → ℂ))
  finite := (inferInstance : Module.Finite ℂ ((ℤˣ × ℤˣ) →₀ (Bool → ℂ)))
  ρ := kleinBField.twistedCrossedProduct.val

/-- The regular twisted bundle has rank `|K₄| · |Bool| = 8`. -/
theorem kleinRegularBundle_finrank : Module.finrank ℂ kleinRegularBundle.V = 8 := by
  change Module.finrank ℂ ((ℤˣ × ℤˣ) →₀ (Bool → ℂ)) = 8
  rw [Module.finrank_finsupp, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_units_int, Fintype.card_bool]

/-- The regular bundle realises the twist: `ρ(ℓ_{a, true}) ρ(ℓ_{c, true}) =
-ρ(ℓ_{c, true}) ρ(ℓ_{a, true})`, the Pauli relation — impossible for an untwisted `K₄`-bundle,
where the two commute. -/
theorem kleinRegularBundle_anticomm :
    kleinRegularBundle.ρ ⟨_, kleinCrossed_mem true kleinA⟩ *
        kleinRegularBundle.ρ ⟨_, kleinCrossed_mem true kleinC⟩ =
      -(kleinRegularBundle.ρ ⟨_, kleinCrossed_mem true kleinC⟩ *
        kleinRegularBundle.ρ ⟨_, kleinCrossed_mem true kleinA⟩) :=
  kleinBField_crossedOp_anticomm

/-- Agreement with the source (Moore–Segal §7.3.1, footnote 18): for a commutative algebra `A`
with a `G`-action, the product of Mathlib's `SkewMonoidAlgebra A G` on the spanning elements
`a ⊗ g = single g a` is `(a₁ ⊗ g₁)(a₂ ⊗ g₂) = a₁ g₁(a₂) ⊗ g₁g₂`.
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
theorem skewMonoidAlgebra_mul_agreement {A G : Type*} [CommSemiring A] [Group G]
    [MulSemiringAction G A] (a₁ a₂ : A) (g₁ g₂ : G) :
    SkewMonoidAlgebra.single g₁ a₁ * SkewMonoidAlgebra.single g₂ a₂ =
      SkewMonoidAlgebra.single (g₁ * g₂) (a₁ * g₁ • a₂) :=
  SkewMonoidAlgebra.single_mul_single

/-- The unit `4 ∈ ℂˣ`. -/
def fourUnit : ℂˣ := Units.mk0 4 (by norm_num)

/-- `fourUnit` is `4`. -/
@[simp]
theorem fourUnit_val : (fourUnit : ℂ) = 4 := rfl

/-- The cocycle `b = δc` of `c(σ) = 2` for `ℤˣ` on a point: `b(σ, σ) = 4`, `b = 1` otherwise. Its
value `4` is not `±1`, so it tells the product `ℓ_{g₂} ℓ_{g₁} = b(g₂, g₁) ℓ_{g₂ g₁}` of (7.11)
from the inverse convention `ℓ_{g₂ g₁} = b(g₂, g₁) ℓ_{g₂} ℓ_{g₁}`, which sign cocycles cannot. -/
def fourBField : ActionBField ℤˣ Unit where
  b _ g h := if g = -1 ∧ h = -1 then fourUnit else 1
  cocycle _ g₁ g₂ g₃ := by
    rcases Int.units_eq_one_or g₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or g₂ with rfl | rfl <;>
      rcases Int.units_eq_one_or g₃ with rfl | rfl <;>
      simp only [one_ne_neg_one_units, mul_one, one_mul, mul_neg, neg_neg, and_self, and_true,
        and_false, ↓reduceIte]
  one_left _ g := by simp only [one_ne_neg_one_units, false_and, ↓reduceIte]
  one_right _ g := by simp only [one_ne_neg_one_units, and_false, ↓reduceIte]

/-- `b(σ, σ) = 4` for `fourBField`. -/
@[simp]
theorem fourBField_b_neg_one (x : Unit) : fourBField.b x (-1) (-1) = fourUnit := by
  simp only [fourBField, and_self, ↓reduceIte]

/-- In the B-field on `pt//ℤˣ` with cocycle `b(σ, σ) = 4`, the loop `ℓ_σ` squares to
`ℓ_σ ℓ_σ = b(σ, σ) ℓ_1 = 4` (Eq. (7.11), `ℓ_{g₂, g₁x} ℓ_{g₁, x} = b_x(g₂, g₁) ℓ_{g₂g₁, x}`). Catches
a product that multiplies by `b⁻¹` (the inverse convention `ℓ_{g₂g₁} = b ℓ_{g₂} ℓ_{g₁}`), which
gives `1/4`, and any basepoint or order convention that misreads `b_x(g₂, g₁)`.
Catalogue: qt-def-explicit-b-field-on-the-action-groupoid-x-g. -/
theorem fourBField_toBField_mul_loop :
    BField.mul (ActionBField.toBField fourBField) ⟨_, _, ActionCategory.homOfPair () (-1)⟩
      ⟨_, _, ActionCategory.homOfPair () (-1)⟩ _ ⟨rfl, rfl⟩ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (4 : ℂ) := by
  show fourBField.b () (-1) (-1) • ((1 : ℂ) • (1 : ℂ)) = (4 : ℂ)
  simp [Units.smul_def]

/-- There is a B-field on `pt//ℤˣ` with `b(σ, σ) = 4` whose loop squares to `ℓ_σ ℓ_σ = 4 ℓ_1`
(Eq. (7.11), `ℓ_{g₂, g₁x} ℓ_{g₁, x} = b_x(g₂, g₁) ℓ_{g₂g₁, x}`; the witness is `fourBField`). False
for a product that multiplies by `b⁻¹` (the inverse convention `ℓ_{g₂g₁} = b ℓ_{g₂} ℓ_{g₁}`): there
`b(σ, σ) = 4` forces `ℓ_σ ℓ_σ = 1/4`. Sign cocycles (`b = ±1 = b⁻¹`) cannot detect this.
Catalogue: qt-def-explicit-b-field-on-the-action-groupoid-x-g. -/
theorem toBField_mul_loop_eq_b :
    ∃ B : ActionBField ℤˣ Unit, (B.b () (-1) (-1) : ℂ) = 4 ∧
      BField.mul (ActionBField.toBField B) ⟨_, _, ActionCategory.homOfPair () (-1)⟩
        ⟨_, _, ActionCategory.homOfPair () (-1)⟩ _ ⟨rfl, rfl⟩ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (4 : ℂ) :=
  ⟨fourBField, by simp, fourBField_toBField_mul_loop⟩

section KleinNotTrivial

/-- The loop `(g, true)` of `Bool//K₄` at the point `true`. -/
def kleinLoop (g : ℤˣ × ℤˣ) : Σ x y : ActionCategory (ℤˣ × ℤˣ) Bool, x ⟶ y :=
  ⟨_, _, ActionCategory.homOfPair true g⟩

/-- The loops at `true` compose like the group: `(g₂, true) ∘ (g₁, true) = (g₂ g₁, true)`. -/
theorem isComposite_kleinLoop (g₂ g₁ : ℤˣ × ℤˣ) :
    IsComposite (kleinLoop g₂) (kleinLoop g₁) (kleinLoop (g₂ * g₁)) := by
  refine ⟨rfl, ?_⟩
  simp only [kleinLoop]
  congr 2
  apply Subtype.ext
  show g₂ * g₁ = g₂ * 1 * g₁
  rw [mul_one]

/-- The Klein B-field on `Bool//K₄` is not isomorphic to the trivial B-field: an isomorphism
rescales the loops at `true` by numbers `c(g) ≠ 0` with `b_true(g₂, g₁) c(g₂ g₁) = c(g₂) c(g₁)`,
which would make `b_true` symmetric, but `b_true(a, c) = -1` and `b_true(c, a) = 1`. -/
theorem kleinGroupoidBField_not_iso_trivialBField :
    IsEmpty (kleinGroupoidBField.Iso (trivialBField (ActionCategory (ℤˣ × ℤˣ) Bool))) := by
  refine ⟨fun e => ?_⟩
  let c : ℤˣ × ℤˣ → ℂ := fun g => e.app (kleinLoop g) (1 : ℂ)
  have hc : ∀ g, c g ≠ 0 := fun g h0 => one_ne_zero (α := ℂ)
    ((e.app (kleinLoop g)).injective (h0.trans (map_zero _).symm))
  have key : ∀ g₂ g₁ : ℤˣ × ℤˣ,
      (kleinBField.b true g₂ g₁ : ℂ) * c (g₂ * g₁) = c g₂ * c g₁ := by
    intro g₂ g₁
    have h := e.map_mul (kleinLoop g₂) (kleinLoop g₁) (kleinLoop (g₂ * g₁))
      (isComposite_kleinLoop g₂ g₁) (1 : ℂ) (1 : ℂ)
    have hm : kleinGroupoidBField.mul (kleinLoop g₂) (kleinLoop g₁) (kleinLoop (g₂ * g₁))
        (isComposite_kleinLoop g₂ g₁) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
          (kleinBField.b true g₂ g₁ : ℂ) •
            (show kleinGroupoidBField.line (kleinLoop (g₂ * g₁)) from (1 : ℂ)) := by
      show kleinBField.b true g₂ g₁ • ((1 : ℂ) • (1 : ℂ)) = (kleinBField.b true g₂ g₁ : ℂ) • (1 : ℂ)
      simp [Units.smul_def]
    rw [hm, map_smul] at h
    exact h
  have h1 := key kleinA kleinC
  have h2 := key kleinC kleinA
  rw [kleinBField_b_true_ac] at h1
  rw [kleinBField_b_true_ca, show kleinC * kleinA = kleinA * kleinC by decide] at h2
  refine hc (kleinA * kleinC) ?_
  have h3 : ((-1 : ℂˣ) : ℂ) * c (kleinA * kleinC) = ((1 : ℂˣ) : ℂ) * c (kleinA * kleinC) := by
    rw [h1, h2, mul_comm]
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h3
  linear_combination (-1 / 2 : ℂ) * h3

end KleinNotTrivial
