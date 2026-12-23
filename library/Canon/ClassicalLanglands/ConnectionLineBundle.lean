import Canon.ClassicalLanglands.ConnectionAlong
import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Line bundles with integrable connection on a group scheme, rigidified at the identity

For a group scheme `A` over `k` and a `k`-scheme `T`, a family over `T` is an invertible sheaf on
`A × T` with an integrable connection relative to `T` and a trivialisation along the identity.
The maps between families over a map of the bases identify the second with the pullback of the
first, and a family is universal if it gives each family by a unique map of the bases.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [CommRing k]

attribute [local instance] sectionsAlgebra

/-- The section `T ⟶ A × T` at the identity of a group scheme `A`. -/
abbrev zeroSection (A T : Over (Spec (CommRingCat.of k))) [GrpObj A] : T ⟶ A ⊗ T :=
  lift (toUnit T ≫ η[A]) (𝟙 T)

variable {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {T T' T'' : Over (Spec (CommRingCat.of k))}

variable (A T) in
/-- A line bundle on `A × T` with an integrable connection relative to `T`, rigidified along the
identity of `A`: the rigidification is a map `L → e_* O_T` whose adjoint `e^* L → O_T` is an
isomorphism.

See more: Laumon, Transformation de Fourier généralisée, 2.1
Convention: `k` may be any ring and `A` any group scheme over it; the source has abelian varieties. -/
structure ConnectionLineBundle : Type (u + 1) where
  /-- The sheaf on `A × T`. -/
  obj : (A ⊗ T).left.Modules
  /-- It is invertible. -/
  isInvertible : Scheme.Modules.IsInvertible obj
  /-- The integrable connection along `A`. -/
  connection : ConnectionAlong (fst A T) (snd A T) obj
  /-- The rigidification. -/
  rigidification : obj ⟶ (Scheme.Modules.pushforward (zeroSection A T).left).obj
    (SheafOfModules.unit T.left.ringCatSheaf)
  /-- It restricts to an isomorphism along the identity section. -/
  isIso_rigidification : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction
    (zeroSection A T).left).homEquiv _ _).symm rigidification)

namespace ConnectionLineBundle

/-- The trivialisation of the fibre at the identity, on the sections over an open. -/
abbrev atZero (L : ConnectionLineBundle A T) (V : (A ⊗ T).left.Opens) :
    Γ(L.obj, V) →+ Γ(T.left, (zeroSection A T).left ⁻¹ᵁ V) :=
  (L.rigidification.app V).hom

lemma zeroSection_comp_map (g : T' ⟶ T) :
    zeroSection A T' ≫ A ◁ g = g ≫ zeroSection A T := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [zeroSection, comp_toUnit_assoc]

lemma preimage_zeroSection (g : T' ⟶ T) (V : (A ⊗ T).left.Opens) :
    (zeroSection A T').left ⁻¹ᵁ (A ◁ g).left ⁻¹ᵁ V ≤
      g.left ⁻¹ᵁ (zeroSection A T).left ⁻¹ᵁ V := by
  have h := congrArg CommaMorphism.left (zeroSection_comp_map (A := A) g)
  exact le_of_eq (congrArg (fun f => f ⁻¹ᵁ V) h)

/-- A map of families over `g : T' ⟶ T`: a horizontal map `L → (1 × g)_* L'` respecting the
rigidifications whose adjoint `(1 × g)^* L → L'` is an isomorphism.

See more: Laumon, Transformation de Fourier généralisée, 2.1 -/
structure Hom (g : T' ⟶ T) (L : ConnectionLineBundle A T) (L' : ConnectionLineBundle A T') where
  /-- The map of sheaves. -/
  map : L.obj ⟶ (Scheme.Modules.pushforward (A ◁ g).left).obj L'.obj
  /-- It identifies `L'` with the pullback of `L`. -/
  isIso_map : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction
    (A ◁ g).left).homEquiv _ _).symm map)
  /-- It commutes with the connections. -/
  isHorizontal : IsHorizontal L.connection L'.connection (A ◁ g)
    (whiskerLeft_fst A g) map
  /-- It commutes with the rigidifications. -/
  map_atZero (V : (A ⊗ T).left.Opens) (s : Γ(L.obj, V)) :
    L'.atZero ((A ◁ g).left ⁻¹ᵁ V) ((map.app V).hom s) =
      pullSection g (preimage_zeroSection g V) (L.atZero V s)

/-- A family `P` over `S` is universal: each family over each `T` is its pullback by a unique
`T ⟶ S`, so `S` is the fine moduli scheme of rigidified line bundles with integrable connection.

See more: Laumon, Transformation de Fourier généralisée, 2.1
Convention: families are classified up to isomorphism, which is the fine moduli problem where rigidified families have no automorphisms, as for abelian varieties. -/
def IsUniversal {S : Over (Spec (CommRingCat.of k))} (P : ConnectionLineBundle A S) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k))) (L : ConnectionLineBundle A T),
    ∃! g : T ⟶ S, Nonempty (Hom g P L)

/-- A section of an invertible sheaf is a frame if, on each smaller open, the functions are
identified with the sections by multiplying it. -/
def IsFrame {Y : Scheme.{u}} (L : Y.Modules) {V : Y.Opens} (s : Γ(L, V)) : Prop :=
  ∀ (W : Y.Opens) (h : W ≤ V),
    Function.Bijective fun a : Γ(Y, W) => a • restrictModuleSection L h s

/-- `L` is the tensor product of `L₁` and `L₂`: there is a pairing of sections, bilinear over
functions, taking frames to frames, with the Leibniz rule for the connections and multiplicative
for the rigidifications.

See more: standard textbooks -/
def IsTensor (L₁ L₂ L : ConnectionLineBundle A T) : Prop :=
  ∃ β : ∀ V : (A ⊗ T).left.Opens, Γ(L₁.obj, V) →+ Γ(L₂.obj, V) →+ Γ(L.obj, V),
    (∀ (V V' : (A ⊗ T).left.Opens) (i : V' ≤ V) s t,
      restrictModuleSection L.obj i (β V s t) =
        β V' (restrictModuleSection L₁.obj i s) (restrictModuleSection L₂.obj i t)) ∧
    (∀ (V : (A ⊗ T).left.Opens) (a : Γ((A ⊗ T).left, V)) s t,
      β V (a • s) t = a • β V s t ∧ β V s (a • t) = a • β V s t) ∧
    (∀ (V : (A ⊗ T).left.Opens) s t, IsFrame L₁.obj s → IsFrame L₂.obj t →
      IsFrame L.obj (β V s t)) ∧
    (∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U)
        (P : vectorFields A U) s t,
      L.connection.act h P (β V s t) =
        β V (L₁.connection.act h P s) t + β V s (L₂.connection.act h P t)) ∧
    ∀ (V : (A ⊗ T).left.Opens) s t,
      L.atZero V (β V s t) = L₁.atZero V s * L₂.atZero V t

end ConnectionLineBundle

variable (A) in
/-- The global one-forms on `A`, as compatible families of linear forms on the vector fields of
the opens: for smooth `A` this is `H⁰(A, Ω¹)`.

See more: standard textbooks
Convention: one-forms are the linear forms on vector fields, which for smooth `A` are the sections of the sheaf of differentials. -/
def globalOneForms : Submodule k (∀ U : A.left.Opens, vectorFields A U →ₗ[Γ(A.left, U)] Γ(A.left, U))
    where
  carrier := {ω | ∀ (U U' : A.left.Opens) (h : U' ≤ U) (P : vectorFields A U),
    restrictSections A h (ω U P) = ω U' (restrictVectorField h P)}
  add_mem' {ω θ} hω hθ U U' h P := by
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, hω U U' h, hθ U U' h]
  zero_mem' U U' h P := by simp
  smul_mem' c ω hω U U' h P := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, hω U U' h]

omit [GrpObj A] in
lemma pullSection_algebraMap {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ A) {U : A.left.Opens}
    {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (c : k) :
    pullSection p h (algebraMap k Γ(A.left, U) c) = algebraMap k Γ(Z.left, V) c := by
  change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ A.hom.appLE ⊤ U _) ≫
    p.left.appLE U V h).hom c = _
  simp only [Category.assoc, Scheme.Hom.appLE_comp_appLE, Over.w]
  rfl

/-- A global function on `T`, pulled back to an open of `A × T`. -/
abbrev pullGlobal (V : (A ⊗ T).left.Opens) : Γ(T.left, ⊤) →+* Γ((A ⊗ T).left, V) :=
  pullSection (snd A T) (U := ⊤) (show V ≤ (snd A T).left ⁻¹ᵁ ⊤ from fun _ _ => trivial)

/-- The value `θ(P)` on an open `V` over `U` of an element `θ` of `Γ(T, O) ⊗ H⁰(A, Ω¹)`, read as
a one-form on `A × T` relative to `T`. -/
def formValue {U : A.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (fst A T).left ⁻¹ᵁ U)
    (P : vectorFields A U) : Γ(T.left, ⊤) ⊗[k] globalOneForms A →+ Γ((A ⊗ T).left, V) :=
  TensorProduct.liftAddHom
    { toFun := fun r =>
        { toFun := fun ω => pullGlobal V r *
            pullSection (fst A T) h (ω.1 U P)
          map_zero' := by simp
          map_add' := fun ω θ => by simp [mul_add] }
      map_zero' := by ext; simp
      map_add' := fun r s => by ext; simp [add_mul] }
    fun c r ω => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Submodule.coe_smul, Pi.smul_apply,
        LinearMap.smul_apply, Algebra.smul_def, map_mul, pullSection_algebraMap]
      ring

/-- The family is `(O, d + θ)`: it has a global frame, equal to `1` along the identity, whose
covariant derivative along each vector field is multiplication by the value of the one-form `θ`.

See more: standard textbooks -/
def ConnectionLineBundle.IsTwistOfTrivial (L : ConnectionLineBundle A T)
    (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A) : Prop :=
  ∃ s : Γ(L.obj, ⊤), ConnectionLineBundle.IsFrame L.obj s ∧ L.atZero ⊤ s = 1 ∧
    ∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U)
      (P : vectorFields A U),
      L.connection.act h P (restrictModuleSection L.obj le_top s) =
        formValue h P θ • restrictModuleSection L.obj le_top s

end ClassicalLanglands
