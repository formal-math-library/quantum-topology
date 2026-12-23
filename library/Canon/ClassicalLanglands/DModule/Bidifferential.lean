import Canon.ClassicalLanglands.DModule.BiOperators

/-!
# Bidifferential operators on functions

A bidifferential operator on an open `U` is a compatible family of `k`-bilinear maps
`O(V) × O(V) → O(V)` which, near every point, is a differential operator of bounded order in each
argument. Differential operators act on them by composition after, and pairs of differential
operators by composition before.

## Main definitions

* `ClassicalLanglands.bidifferentialOperatorsOn`: the bidifferential operators on an open.
* `ClassicalLanglands.bidifferentialPostcomp`, `ClassicalLanglands.bidifferentialPrecomp`: the
  two actions.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct
  MulOpposite

namespace ClassicalLanglands

section Lift

variable {k A A' M : Type*} [CommRing k] [NonUnitalNonAssocSemiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] [NonUnitalNonAssocSemiring A'] [Module k A']
  [SMulCommClass k A' A'] [IsScalarTower k A' A'] [AddCommMonoid M] [Module k M]

/-- A bilinear family of endomorphisms reversing products on pairs reverses products. -/
theorem lift_antimul (β : A →ₗ[k] A' →ₗ[k] Module.End k M)
    (h : ∀ P Q P' Q', β (P * P') (Q * Q') = β P' Q' * β P Q) (E E' : A ⊗[k] A') :
    TensorProduct.lift β (E * E') = TensorProduct.lift β E' * TensorProduct.lift β E := by
  induction E using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, mul_zero]
  | add E₁ E₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, mul_add]
  | tmul P Q =>
    induction E' using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, zero_mul]
    | add E₁ E₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, add_mul]
    | tmul P' Q' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, h]

/-- An endomorphism commuting with the values on pairs commutes with all values. -/
theorem lift_commute (β : A →ₗ[k] A' →ₗ[k] Module.End k M) (p : Module.End k M)
    (h : ∀ P Q, p * β P Q = β P Q * p) (E : A ⊗[k] A') :
    p * TensorProduct.lift β E = TensorProduct.lift β E * p := by
  induction E using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero, zero_mul]
  | add E₁ E₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
  | tmul P Q => rw [TensorProduct.lift.tmul, h]

omit [SMulCommClass k A A] [IsScalarTower k A A] [SMulCommClass k A' A']
  [IsScalarTower k A' A'] in
/-- Families compatible on pairs are compatible. -/
theorem lift_natural {B B' N : Type*} [AddCommMonoid B] [Module k B] [AddCommMonoid B']
    [Module k B'] [AddCommMonoid N] [Module k N] (β : A →ₗ[k] A' →ₗ[k] Module.End k M)
    (γ : B →ₗ[k] B' →ₗ[k] Module.End k N) (F : A ⊗[k] A' → B ⊗[k] B') (r : M →ₗ[k] N)
    (hF₀ : F 0 = 0) (hF : ∀ x y, F (x + y) = F x + F y) (f : A → B) (g : A' → B')
    (hfg : ∀ P Q, F (P ⊗ₜ[k] Q) = f P ⊗ₜ[k] g Q)
    (h : ∀ P Q, r.comp (β P Q) = (γ (f P) (g Q)).comp r) (E : A ⊗[k] A') :
    r.comp (TensorProduct.lift β E) = (TensorProduct.lift γ (F E)).comp r := by
  induction E using TensorProduct.induction_on with
  | zero => rw [hF₀, map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add E₁ E₂ h₁ h₂ =>
    rw [hF, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
  | tmul P Q => rw [hfg, TensorProduct.lift.tmul, TensorProduct.lift.tmul, h]

end Lift

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- A family of `k`-bilinear maps of functions on the opens inside `U`. -/
abbrev SectionwiseBilinear (U : X.left.Opens) : Type u :=
  ∀ V : {V : X.left.Opens // V ≤ U}, Γ(X.left, V.1) →ₗ[k] Γ(X.left, V.1) →ₗ[k] Γ(X.left, V.1)

/-- The bidifferential operators `O × O → O` on an open `U` of a scheme over `k`: families of
`k`-bilinear maps commuting with restriction, which near every point of `U` are differential
operators of bounded order in each of the two arguments.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Wikipedia, Differential operator
Convention: for the diagonal `X → X ×_k X` these stand for the transfer module, `D_X ⊗_{O_X} D_X` when `X` is smooth in characteristic zero. -/
def bidifferentialOperatorsOn (U : X.left.Opens) : Submodule k (SectionwiseBilinear X U) where
  carrier := {Φ | (∀ (V W : {V : X.left.Opens // V ≤ U}) (h : W.1 ≤ V.1) (a b : Γ(X.left, V.1)),
      restrictSections X h (Φ V a b) = Φ W (restrictSections X h a) (restrictSections X h b)) ∧
    ∀ x ∈ U, ∃ W : X.left.Opens, x ∈ W ∧ ∃ n : ℕ, ∀ V : {V : X.left.Opens // V ≤ U}, V.1 ≤ W →
      ∀ a, IsDifferentialOperatorLE Γ(X.left, V.1) n (Φ V a) ∧
        IsDifferentialOperatorLE Γ(X.left, V.1) n ((Φ V).flip a)}
  zero_mem' := ⟨fun _ _ _ _ _ => map_zero _, fun _ _ => ⟨⊤, trivial, 0, fun _ _ _ =>
    ⟨IsDifferentialOperatorLE.zero 0, IsDifferentialOperatorLE.zero 0⟩⟩⟩
  add_mem' {Φ Ψ} hΦ hΨ := ⟨fun V W h a b => by
      simp only [Pi.add_apply, LinearMap.add_apply, map_add, hΦ.1 V W h, hΨ.1 V W h],
    fun x hx => by
      obtain ⟨W, hW, m, hm⟩ := hΦ.2 x hx
      obtain ⟨W', hW', n, hn⟩ := hΨ.2 x hx
      refine ⟨W ⊓ W', ⟨hW, hW'⟩, max m n, fun V hV a => ⟨?_, ?_⟩⟩
      · exact ((hm V (hV.trans inf_le_left) a).1.mono (le_max_left m n)).add
          ((hn V (hV.trans inf_le_right) a).1.mono (le_max_right m n))
      · exact ((hm V (hV.trans inf_le_left) a).2.mono (le_max_left m n)).add
          ((hn V (hV.trans inf_le_right) a).2.mono (le_max_right m n))⟩
  smul_mem' c Φ hΦ := ⟨fun V W h a b => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, hΦ.1 V W h],
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := hΦ.2 x hx
      exact ⟨W, hW, n, fun V hV a => ⟨(hn V hV a).1.smul c, (hn V hV a).2.smul c⟩⟩⟩

/-- The `k`-module of bidifferential operators on an open. -/
def Bidifferential (U : X.left.Opens) : Type u := bidifferentialOperatorsOn X U

instance Bidifferential.addCommGroup (U : X.left.Opens) : AddCommGroup (Bidifferential X U) :=
  letI : AddCommMonoid (Bidifferential X U) := (bidifferentialOperatorsOn X U).addCommMonoid
  letI : Module k (Bidifferential X U) := (bidifferentialOperatorsOn X U).module
  Module.addCommMonoidToAddCommGroup k

instance Bidifferential.module (U : X.left.Opens) : Module k (Bidifferential X U) :=
  (bidifferentialOperatorsOn X U).module

variable {X}

@[ext]
theorem Bidifferential.ext {U : X.left.Opens} {Φ Ψ : Bidifferential X U}
    (h : ∀ V a b, Φ.1 V a b = Ψ.1 V a b) : Φ = Ψ :=
  Subtype.ext (funext fun V => LinearMap.ext₂ (h V))

variable (X) in
/-- Multiplication of functions, as a bidifferential operator of order zero. -/
def bidifferentialMul (U : X.left.Opens) : Bidifferential X U :=
  ⟨fun V => LinearMap.mul k Γ(X.left, V.1), fun V W h a b => map_mul _ a b, fun x _ =>
    ⟨⊤, trivial, 0, fun V _ a => ⟨fun c b => mul_left_comm a c b, fun c b => mul_assoc c b _⟩⟩⟩

theorem bidifferentialMul_apply {U : X.left.Opens} (V : {V : X.left.Opens // V ≤ U})
    (a b : Γ(X.left, V.1)) : (bidifferentialMul X U).1 V a b = a * b :=
  rfl

/-- Restriction of bidifferential operators. -/
def restrictBidifferential {U U' : X.left.Opens} (h : U' ≤ U) :
    Bidifferential X U →ₗ[k] Bidifferential X U' where
  toFun Φ := ⟨fun V => Φ.1 ⟨V.1, V.2.trans h⟩,
    fun V W hVW a b => Φ.2.1 ⟨V.1, V.2.trans h⟩ ⟨W.1, W.2.trans h⟩ hVW a b,
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := Φ.2.2 x (h hx)
      exact ⟨W, hW, n, fun V hV => hn ⟨V.1, V.2.trans h⟩ hV⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A bidifferential operator followed by an operator: `(a, b) ↦ P (Φ (a, b))`. -/
def bidifferentialComp {U : X.left.Opens} (P : differentialOperatorsOn X U) :
    Module.End k (Bidifferential X U) where
  toFun Φ := ⟨fun V => (Φ.1 V).compr₂ (P.1 V),
    fun V W h a b => (P.2.1 V W h _).trans (congrArg (P.1 W) (Φ.2.1 V W h a b)),
    fun x hx => by
      obtain ⟨W, hW, m, hm⟩ := P.2.2 x hx
      obtain ⟨W', hW', n, hn⟩ := Φ.2.2 x hx
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, m + n, fun V hV a =>
        ⟨(hm V (hV.trans inf_le_left)).comp (hn V (hV.trans inf_le_right) a).1,
          (hm V (hV.trans inf_le_left)).comp (hn V (hV.trans inf_le_right) a).2⟩⟩⟩
  map_add' Φ Ψ := Bidifferential.ext fun V a b => map_add (P.1 V) _ _
  map_smul' c Φ := Bidifferential.ext fun V a b => map_smul (P.1 V) c _

theorem bidifferentialComp_apply {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (Φ : Bidifferential X U) (V : {V : X.left.Opens // V ≤ U})
    (a b : Γ(X.left, V.1)) : (bidifferentialComp P Φ).1 V a b = P.1 V (Φ.1 V a b) :=
  rfl

/-- Composition after, as an action. -/
def bidifferentialPostcomp {U : X.left.Opens} :
    differentialOperatorsOn X U →ₐ[k] Module.End k (Bidifferential X U) where
  toFun P := bidifferentialComp P
  map_one' := LinearMap.ext fun Φ => Bidifferential.ext fun V a b =>
    bidifferentialComp_apply 1 Φ V a b
  map_mul' P Q := LinearMap.ext fun Φ => Bidifferential.ext fun V a b =>
    bidifferentialComp_apply (P * Q) Φ V a b
  map_zero' := LinearMap.ext fun Φ => Bidifferential.ext fun V a b =>
    bidifferentialComp_apply 0 Φ V a b
  map_add' P Q := LinearMap.ext fun Φ => Bidifferential.ext fun V a b =>
    bidifferentialComp_apply (P + Q) Φ V a b
  commutes' c := LinearMap.ext fun Φ => Bidifferential.ext fun V a b =>
    bidifferentialComp_apply (algebraMap k _ c) Φ V a b

/-- A bidifferential operator after an operator in the first argument:
`(a, b) ↦ Φ (P a, b)`. -/
def bidifferentialCompFirst {U : X.left.Opens} (P : differentialOperatorsOn X U) :
    Module.End k (Bidifferential X U) where
  toFun Φ := ⟨fun V => (Φ.1 V).comp (P.1 V),
    fun V W h a b => (Φ.2.1 V W h _ b).trans
      (congrArg (fun c => Φ.1 W c (restrictSections X h b)) (P.2.1 V W h a)),
    fun x hx => by
      obtain ⟨W, hW, m, hm⟩ := P.2.2 x hx
      obtain ⟨W', hW', n, hn⟩ := Φ.2.2 x hx
      refine ⟨W ⊓ W', ⟨hW, hW'⟩, n + m, fun V hV a => ⟨?_, ?_⟩⟩
      · exact (hn V (hV.trans inf_le_right) (P.1 V a)).1.mono (Nat.le_add_right n m)
      · exact (hn V (hV.trans inf_le_right) a).2.comp (hm V (hV.trans inf_le_left))⟩
  map_add' _ _ := Bidifferential.ext fun _ _ _ => rfl
  map_smul' _ _ := Bidifferential.ext fun _ _ _ => rfl

/-- A bidifferential operator after an operator in the second argument:
`(a, b) ↦ Φ (a, Q b)`. -/
def bidifferentialCompSecond {U : X.left.Opens} (Q : differentialOperatorsOn X U) :
    Module.End k (Bidifferential X U) where
  toFun Φ := ⟨fun V => (Φ.1 V).compl₂ (Q.1 V),
    fun V W h a b => (Φ.2.1 V W h a _).trans
      (congrArg (Φ.1 W (restrictSections X h a)) (Q.2.1 V W h b)),
    fun x hx => by
      obtain ⟨W, hW, m, hm⟩ := Q.2.2 x hx
      obtain ⟨W', hW', n, hn⟩ := Φ.2.2 x hx
      refine ⟨W ⊓ W', ⟨hW, hW'⟩, n + m, fun V hV a => ⟨?_, ?_⟩⟩
      · exact (hn V (hV.trans inf_le_right) a).1.comp (hm V (hV.trans inf_le_left))
      · exact (hn V (hV.trans inf_le_right) (Q.1 V a)).2.mono (Nat.le_add_right n m)⟩
  map_add' _ _ := Bidifferential.ext fun _ _ _ => rfl
  map_smul' _ _ := Bidifferential.ext fun _ _ _ => rfl

theorem bidifferentialCompFirst_apply {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (Φ : Bidifferential X U) (V : {V : X.left.Opens // V ≤ U})
    (a b : Γ(X.left, V.1)) : (bidifferentialCompFirst P Φ).1 V a b = Φ.1 V (P.1 V a) b :=
  rfl

theorem bidifferentialCompSecond_apply {U : X.left.Opens} (Q : differentialOperatorsOn X U)
    (Φ : Bidifferential X U) (V : {V : X.left.Opens // V ≤ U})
    (a b : Γ(X.left, V.1)) : (bidifferentialCompSecond Q Φ).1 V a b = Φ.1 V a (Q.1 V b) :=
  rfl

/-- Pairs of operators before bidifferential operators, bilinearly in the pair. -/
def bidifferentialPrecompBilinear (U : X.left.Opens) :
    differentialOperatorsOn X U →ₗ[k] differentialOperatorsOn X U →ₗ[k]
      Module.End k (Bidifferential X U) where
  toFun P :=
    { toFun := fun Q => (bidifferentialCompSecond Q).comp (bidifferentialCompFirst P)
      map_add' := fun Q Q' => LinearMap.ext fun Φ => Bidifferential.ext fun V a b =>
        map_add (Φ.1 V (P.1 V a)) (Q.1 V b) (Q'.1 V b)
      map_smul' := fun c Q => LinearMap.ext fun Φ => Bidifferential.ext fun V a b =>
        map_smul (Φ.1 V (P.1 V a)) c (Q.1 V b) }
  map_add' P P' := LinearMap.ext fun Q => LinearMap.ext fun Φ =>
    Bidifferential.ext fun V a b =>
      DFunLike.congr_fun (map_add (Φ.1 V) (P.1 V a) (P'.1 V a)) (Q.1 V b)
  map_smul' c P := LinearMap.ext fun Q => LinearMap.ext fun Φ =>
    Bidifferential.ext fun V a b =>
      DFunLike.congr_fun (map_smul (Φ.1 V) c (P.1 V a)) (Q.1 V b)

/-- Composition of bidifferential operators before with pairs of operators:
`Φ (P ⊗ Q) (a, b) = Φ (P a, Q b)`. -/
def bidifferentialPrecomp (U : X.left.Opens) :
    BiOperators X U →ₗ[k] Module.End k (Bidifferential X U) :=
  TensorProduct.lift (bidifferentialPrecompBilinear U)

theorem bidifferentialPrecomp_tmul_apply {U : X.left.Opens} (P Q : differentialOperatorsOn X U)
    (Φ : Bidifferential X U) (V : {V : X.left.Opens // V ≤ U})
    (a b : Γ(X.left, V.1)) :
    (bidifferentialPrecomp U (P ⊗ₜ[k] Q) Φ).1 V a b = Φ.1 V (P.1 V a) (Q.1 V b) := by
  rw [bidifferentialPrecomp, TensorProduct.lift.tmul]
  rfl

theorem bidifferentialPrecompBilinear_mul {U : X.left.Opens}
    (P Q P' Q' : differentialOperatorsOn X U) :
    bidifferentialPrecompBilinear U (P * P') (Q * Q') =
      bidifferentialPrecompBilinear U P' Q' * bidifferentialPrecompBilinear U P Q :=
  LinearMap.ext fun _ => Bidifferential.ext fun _ _ _ => rfl

theorem bidifferentialPrecompBilinear_commute {U : X.left.Opens}
    (P Q Q' : differentialOperatorsOn X U) :
    bidifferentialComp P * bidifferentialPrecompBilinear U Q Q' =
      bidifferentialPrecompBilinear U Q Q' * bidifferentialComp P :=
  LinearMap.ext fun _ => Bidifferential.ext fun _ _ _ => rfl

theorem bidifferentialPrecompBilinear_one (U : X.left.Opens) :
    bidifferentialPrecompBilinear (X := X) U 1 1 = 1 :=
  LinearMap.ext fun _ => Bidifferential.ext fun _ _ _ => rfl

theorem bidifferentialPrecompBilinear_restrict {U U' : X.left.Opens} (h : U' ≤ U)
    (P Q : differentialOperatorsOn X U) :
    (restrictBidifferential h).comp (bidifferentialPrecompBilinear U P Q) =
      (bidifferentialPrecompBilinear U' (restrictOperators X h P)
        (restrictOperators X h Q)).comp (restrictBidifferential h) :=
  LinearMap.ext fun _ => Bidifferential.ext fun _ _ _ => rfl

theorem bidifferentialPrecomp_one (U : X.left.Opens) :
    bidifferentialPrecomp U ((1 : differentialOperatorsOn X U) ⊗ₜ[k] 1) = 1 := by
  unfold bidifferentialPrecomp
  rw [TensorProduct.lift.tmul]
  exact bidifferentialPrecompBilinear_one U

theorem bidifferentialPrecomp_mul (U : X.left.Opens) (E E' : BiOperators X U) :
    bidifferentialPrecomp U (E * E') = bidifferentialPrecomp U E' * bidifferentialPrecomp U E :=
  lift_antimul (bidifferentialPrecompBilinear (X := X) U)
    bidifferentialPrecompBilinear_mul E E'

/-- The two actions commute. -/
theorem bidifferentialPostcomp_precomp {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (E : BiOperators X U) :
    bidifferentialComp P * bidifferentialPrecomp U E =
      bidifferentialPrecomp U E * bidifferentialComp P :=
  lift_commute (bidifferentialPrecompBilinear (X := X) U) (bidifferentialComp P)
    (bidifferentialPrecompBilinear_commute P) E

theorem restrictBidifferential_postcomp {U U' : X.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn X U) (Φ : Bidifferential X U) :
    restrictBidifferential h (bidifferentialComp P Φ) =
      bidifferentialComp (restrictOperators X h P) (restrictBidifferential h Φ) :=
  rfl

theorem restrictBidifferential_precomp {U U' : X.left.Opens} (h : U' ≤ U) (E : BiOperators X U) :
    (restrictBidifferential h).comp (bidifferentialPrecomp U E) =
      (bidifferentialPrecomp U' (restrictBiOperators X h E)).comp (restrictBidifferential h) :=
  lift_natural (bidifferentialPrecompBilinear (X := X) U)
    (bidifferentialPrecompBilinear (X := X) U') (restrictBiOperators X h) (restrictBidifferential h)
    (map_zero _) (map_add _) (restrictOperators X h) (restrictOperators X h)
    (restrictBiOperators_tmul X h) (bidifferentialPrecompBilinear_restrict h) E

end ClassicalLanglands
