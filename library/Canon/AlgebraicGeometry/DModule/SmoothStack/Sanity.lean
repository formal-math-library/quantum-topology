import Canon.AlgebraicGeometry.DModule.SmoothStack
import Canon.AlgebraicGeometry.DModule.DAlgebra
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Defs
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

noncomputable section

open CategoryTheory Opposite Polynomial

universe u

namespace Algebra.OmegaComplex

/-- The de Rham complex of `𝔸¹_ℚ` (`Ω¹` trivialised by `dx`), `d⁰ = d/dx`, repeated
in every degree with zero differentials elsewhere. -/
def deRhamLine : OmegaComplex ℚ ℚ[X] where
  X _ := ModuleCat.of ℚ[X] ℚ[X]
  d i := if i = 0 then (derivative (R := ℚ)).toAddMonoidHom else 0
  d_d i x := by
    split_ifs with h₁ h₂ <;> first | omega | simp
  d_algebraMap i c x := by
    change ℚ[X] at x
    split_ifs
    · simp [Polynomial.algebraMap_eq, derivative_mul]
    · simp
  order_le_one i a b x := by
    change ℚ[X] at x
    split_ifs
    · simp only [LinearMap.toAddMonoidHom_coe, smul_eq_mul, derivative_mul]
      ring
    · simp
  commutator_commutator i a x := by
    split_ifs with h₁ h₂ <;> first | omega | simp

/-- An Ω-complex need not have an `A`-linear differential: in the de Rham complex of `𝔸¹_ℚ`,
`d(x · 1) = 1 ≠ 0 = x · d(1)`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem exists_d_not_linear :
    ∃ F : OmegaComplex ℚ ℚ[X], ¬ ∀ (a : ℚ[X]) (x : F.X 0), F.d 0 (a • x) = a • F.d 0 x :=
  ⟨deRhamLine, fun h => by
    have h1 := h Polynomial.X (1 : ℚ[X])
    change derivative (Polynomial.X * 1 : ℚ[X]) = Polynomial.X * derivative (1 : ℚ[X]) at h1
    simp at h1⟩

/-- The char-2 anomaly is excluded: no Ω-complex over `𝔽₂[x]` is, degreewise, `𝔽₂[x]` with
`d = d/dx` (there `[d, x] ∘ [d, x] = 1 ≠ 0`, so `(dx)² = 0` fails).
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem not_derivative_charTwo (F : OmegaComplex (ZMod 2) (ZMod 2)[X])
    (e : ∀ i, F.X i ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X])
    (he : ∀ i (x : F.X i), e (i + 1) (F.d i x) = derivative (e i x)) : False := by
  obtain ⟨i⟩ : Nonempty ℤ := ⟨0⟩
  have h := congrArg (e (i + 1 + 1)) (F.commutator_commutator i Polynomial.X ((e i).symm 1))
  simp only [map_sub, LinearEquiv.map_smul, he, LinearEquiv.apply_symm_apply, smul_eq_mul,
    map_zero] at h
  simp at h

/-- Over `k = A`, `d` is `A`-linear (`d_algebraMap` at `k = A`); so `ℚ[t]` with `d = d/dt` is
not an Ω-complex over `k = A = ℚ[t]`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem d_smul_of_self {A : Type u} [CommRing A] (F : OmegaComplex A A) (i : ℤ) (a : A)
    (x : F.X i) : F.d i (a • x) = a • F.d i x := by
  simpa using F.d_algebraMap i a x

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- The `Ω¹`-action `[d, a]` of an Ω-complex is `A`-linear: `[d, a](b x) = b [d, a](x)`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem commutator_linear (F : OmegaComplex k A) (i : ℤ) (a b : A) (x : F.X i) :
    F.d i (a • b • x) - a • F.d i (b • x) = b • (F.d i (a • x) - a • F.d i x) := by
  have h := F.order_le_one i a b x
  rw [smul_sub, smul_comm b a (F.d i x), ← sub_eq_zero, ← h]
  abel

/-- A morphism of Ω-complexes sends `d`-cycles to `d`-cycles.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem hom_map_cycle {F G : OmegaComplex k A} (α : F ⟶ G) (i : ℤ) (x : F.X i)
    (hx : F.d i x = 0) : G.d i ((Hom.f α i).hom x) = 0 := by
  rw [← Hom.comm, hx, map_zero]

/-- `f_·` along the identity, back to the identity. -/
def pushforwardIdHom (F : OmegaComplex k A) : (pushforward (AlgHom.id k A)).obj F ⟶ F :=
  ⟨fun _ => ModuleCat.ofHom
      (LinearMap.mk (AddHom.mk (fun x => x) fun _ _ => rfl) fun _ _ => rfl),
    fun _ _ => rfl⟩

/-- The identity into `f_·` along the identity. -/
def pushforwardIdInv (F : OmegaComplex k A) : F ⟶ (pushforward (AlgHom.id k A)).obj F :=
  ⟨fun _ => ModuleCat.ofHom
      (LinearMap.mk (AddHom.mk (fun x => x) fun _ _ => rfl) fun _ _ => rfl),
    fun _ _ => rfl⟩

/-- Push-forward along the identity of `Spec A` is isomorphic to the identity functor.
Catalogue: rt-con-pull-back-functor-complexes-along-morphism-smooth-varieties. -/
theorem nonempty_pushforward_id_iso :
    Nonempty (pushforward (AlgHom.id k A) ≅ 𝟭 (OmegaComplex k A)) :=
  ⟨NatIso.ofComponents (fun F => ⟨pushforwardIdHom F, pushforwardIdInv F,
      Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)),
      Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))⟩)
    (fun _ => Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))⟩

/-- Push-forward is functorial in the morphism: `(g ∘ f)_·` and `g_· ∘ f_·` have the same
differential, in the same degrees.
Catalogue: rt-con-pull-back-functor-complexes-along-morphism-smooth-varieties. -/
theorem pushforward_comp_d {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
    [Algebra k C] (φ : B →ₐ[k] A) (ψ : C →ₐ[k] B) (F : OmegaComplex k A) (i : ℤ) (x : F.X i) :
    ((pushforward (φ.comp ψ)).obj F).d i x =
      ((pushforward ψ).obj ((pushforward φ).obj F)).d i x :=
  rfl

section Cartesian

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The Cartesian condition is BD's: for any left adjoint `f_Ω^· ⊣ f_·`, an arrow
`u : F → f_· G` is universal iff the map `f_Ω^· F → G` adjoint to `u` is an isomorphism.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem existsUnique_iff_isIso {φ : B →ₐ[k] A} {L : OmegaComplex k B ⥤ OmegaComplex k A}
    (adj : L ⊣ pushforward φ) {F : OmegaComplex k B} {G : OmegaComplex k A}
    (u : F ⟶ (pushforward φ).obj G) :
    (∀ (G' : OmegaComplex k A) (g : F ⟶ (pushforward φ).obj G'),
      ∃! h : G ⟶ G', u ≫ (pushforward φ).map h = g) ↔
      IsIso ((adj.homEquiv F G).symm u) := by
  set m := (adj.homEquiv F G).symm u with hm
  have key : ∀ (G' : OmegaComplex k A) (h : G ⟶ G'),
      adj.homEquiv F G' (m ≫ h) = u ≫ (pushforward φ).map h := by
    intro G' h
    rw [adj.homEquiv_naturality_right, hm, Equiv.apply_symm_apply]
  constructor
  · intro H
    obtain ⟨h, hh, -⟩ := H (L.obj F) (adj.unit.app F)
    have h1 : m ≫ h = 𝟙 _ :=
      (adj.homEquiv _ _).injective (by rw [key, hh, adj.homEquiv_id])
    obtain ⟨_, _, huniq⟩ := H G u
    have e1 := huniq (h ≫ m) (by
      beta_reduce
      rw [← key, ← Category.assoc, h1, Category.id_comp, hm, Equiv.apply_symm_apply])
    have e2 := huniq (𝟙 G) (by simp)
    exact ⟨h, h1, e1.trans e2.symm⟩
  · intro hiso G' g
    refine ⟨inv m ≫ (adj.homEquiv F G').symm g, ?_, fun h hh => ?_⟩
    · beta_reduce
      rw [← key, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Equiv.apply_symm_apply]
    · beta_reduce at hh
      rw [← key] at hh
      rw [← hh, Equiv.symm_apply_apply, IsIso.inv_hom_id_assoc]

/-- A universal arrow to `f_·` along the identity is injective in every degree.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem injective_of_existsUnique {F G : OmegaComplex k A}
    (u : F ⟶ (pushforward (AlgHom.id k A)).obj G)
    (hu : ∀ (G' : OmegaComplex k A) (g : F ⟶ (pushforward (AlgHom.id k A)).obj G'),
      ∃! h : G ⟶ G', u ≫ (pushforward (AlgHom.id k A)).map h = g) (i : ℤ) :
    Function.Injective (Hom.f u i).hom := by
  obtain ⟨h, hh, -⟩ := hu F (pushforwardIdInv F)
  intro x y hxy
  have hx : (Hom.f h i).hom ((Hom.f u i).hom x) = x :=
    congrArg (fun α => (Hom.f α i).hom x) hh
  have hy : (Hom.f h i).hom ((Hom.f u i).hom y) = y :=
    congrArg (fun α => (Hom.f α i).hom y) hh
  rw [← hx, ← hy, hxy]

end Cartesian

variable (k A) in
/-- The trivial `D_X`-algebra `A` over `X = Spec k` (`Θ_X = 0`, zero connection). -/
def trivialDAlgebra : DAlgebra k k A where
  conn := 0
  conn_algebraMap ξ a := by
    have h : ξ a = 0 := by simpa using ξ.map_algebraMap a
    simp [h]
  conn_mul _ _ _ := by simp
  conn_lie _ _ := by simp [Ring.lie_def]

/-- The commutator `[d, a] : F^i → F^{i+1}`, `A`-linear. -/
def commutator (F : OmegaComplex k A) (i : ℤ) (a : A) : F.X i →ₗ[A] F.X (i + 1) where
  toFun x := F.d i (a • x) - a • F.d i x
  map_add' x y := by simp only [smul_add, map_add]; abel
  map_smul' b x := commutator_linear F i a b x

/-- `[d, a] x = d (a x) - a d x`. -/
theorem commutator_apply (F : OmegaComplex k A) (i : ℤ) (a : A) (x : F.X i) :
    F.commutator i a x = F.d i (a • x) - a • F.d i x := rfl

/-- `a ↦ [d, a]` as a `k`-derivation into `Hom_A(F^i, F^{i+1})` (`k` acting through
`A`). -/
def commutatorDerivation (F : OmegaComplex k A) (i : ℤ) :
    letI : Module k (F.X i →ₗ[A] F.X (i + 1)) := Module.compHom _ (algebraMap k A)
    haveI : IsScalarTower k A (F.X i →ₗ[A] F.X (i + 1)) :=
      ⟨fun c a f => by
        change (c • a) • f = algebraMap k A c • a • f
        rw [Algebra.smul_def, mul_smul]⟩
    Derivation k A (F.X i →ₗ[A] F.X (i + 1)) :=
  letI : Module k (F.X i →ₗ[A] F.X (i + 1)) := Module.compHom _ (algebraMap k A)
  haveI : IsScalarTower k A (F.X i →ₗ[A] F.X (i + 1)) :=
    ⟨fun c a f => by
      change (c • a) • f = algebraMap k A c • a • f
      rw [Algebra.smul_def, mul_smul]⟩
  Derivation.mk'
    { toFun := F.commutator i
      map_add' := fun a b => by
        ext x
        simp only [commutator_apply, LinearMap.add_apply, add_smul, map_add]
        abel
      map_smul' := fun c a => by
        ext x
        change F.d i ((c • a) • x) - (c • a) • F.d i x =
          algebraMap k A c • (F.d i (a • x) - a • F.d i x)
        rw [Algebra.smul_def, mul_smul, mul_smul, F.d_algebraMap, smul_sub] }
    fun a b => by
      ext x
      change F.d i ((a * b) • x) - (a * b) • F.d i x =
        a • (F.d i (b • x) - b • F.d i x) + b • (F.d i (a • x) - a • F.d i x)
      rw [← sub_eq_zero, ← F.order_le_one i a b x, mul_smul, mul_smul, smul_sub, smul_sub,
        smul_comm b a]
      abel

/-- The `Ω¹`-action `Ω[A⁄k] → Hom_A(F^i, F^{i+1})`, `da ↦ [d, a]`. -/
def act (F : OmegaComplex k A) (i : ℤ) : Ω[A⁄k] →ₗ[A] F.X i →ₗ[A] F.X (i + 1) :=
  letI : Module k (F.X i →ₗ[A] F.X (i + 1)) := Module.compHom _ (algebraMap k A)
  haveI : IsScalarTower k A (F.X i →ₗ[A] F.X (i + 1)) :=
    ⟨fun c a f => by
      change (c • a) • f = algebraMap k A c • a • f
      rw [Algebra.smul_def, mul_smul]⟩
  (F.commutatorDerivation i).liftKaehlerDifferential

/-- `da` acts by `[d, a]`. -/
theorem act_D (F : OmegaComplex k A) (i : ℤ) (a : A) (x : F.X i) :
    F.act i (KaehlerDifferential.D k A a) x = F.d i (a • x) - a • F.d i x := by
  let _ : Module k (F.X i →ₗ[A] F.X (i + 1)) := Module.compHom _ (algebraMap k A)
  have _ : IsScalarTower k A (F.X i →ₗ[A] F.X (i + 1)) :=
    ⟨fun c a f => by
      change (c • a) • f = algebraMap k A c • a • f
      rw [Algebra.smul_def, mul_smul]⟩
  exact congrArg (fun f => f x) ((F.commutatorDerivation i).liftKaehlerDifferential_comp_D a)

/-- Anticommutation `[d, a] [d, b] = -[d, b] [d, a]`, from `d² = 0` and order `≤ 1` alone.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem commutator_anticomm (F : OmegaComplex k A) (i : ℤ) (a b : A) (x : F.X i) :
    F.commutator (i + 1) a (F.commutator i b x) + F.commutator (i + 1) b (F.commutator i a x)
      = 0 := by
  have h1 := F.order_le_one (i + 1) a b (F.d i x)
  have h2 := congrArg (F.d (i + 1)) (F.order_le_one i a b x)
  simp only [map_add, map_sub, F.d_d, map_zero, smul_zero, add_zero] at h1 h2
  simp only [commutator_apply, map_sub, F.d_d, smul_zero]
  rw [smul_comm b a (F.d i x)]
  linear_combination (norm := module) -h1 - h2

/-- `A`-linear maps out of `Ω[A⁄k]` agree if they agree on every `da`. -/
theorem ext_D {M : Type*} [AddCommGroup M] [Module A M] {f g : Ω[A⁄k] →ₗ[A] M}
    (h : ∀ a, f (KaehlerDifferential.D k A a) = g (KaehlerDifferential.D k A a)) : f = g := by
  ext ω
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, hx]

/-- `Ω_A = ⋀ Ω¹_A` acts: `ω ∧ ω` acts by zero for every `ω ∈ Ω¹_{A/k}`, not only for `ω = da`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem act_act (F : OmegaComplex k A) (i : ℤ) (ω : Ω[A⁄k]) (x : F.X i) :
    F.act (i + 1) ω (F.act i ω x) = 0 := by
  set β := (F.act (i + 1)).compl₂ ((F.act i).flip x) with hβ
  have hanti : β + β.flip = 0 := by
    refine ext_D fun a => ext_D fun b => ?_
    change (F.act (i + 1)) (KaehlerDifferential.D k A a) ((F.act i) (KaehlerDifferential.D k A b) x)
      + (F.act (i + 1)) (KaehlerDifferential.D k A b) ((F.act i) (KaehlerDifferential.D k A a) x)
      = 0
    simp only [act_D]
    exact F.commutator_anticomm i a b x
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  change β ω ω = 0
  induction hmem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    rw [hβ, LinearMap.compl₂_apply, LinearMap.flip_apply, act_D, act_D]
    exact F.commutator_commutator i a x
  | zero => simp
  | add y z _ _ hy hz =>
    have h := congrArg (fun f => f y z) hanti
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply] at h
    simp only [map_add, LinearMap.add_apply, hy, hz, zero_add, add_zero]
    exact (add_comm _ _).trans h
  | smul a y _ hy => simp [hy]

variable (k A) in
/-- The `D_XΩ/X`-complex of the trivial `D_X`-algebra over `Spec k` attached to `F`. -/
def toDAlgebra (F : OmegaComplex k A) : (trivialDAlgebra k A).OmegaComplex where
  obj := F.X
  d := F.d
  d_d := F.d_d
  act := F.act
  act_act := F.act_act
  d_smul n b m := by rw [act_D]; abel
  d_act n c m := by
    rw [act_D, act_D, map_sub, F.d_d, F.d_d, smul_zero]; simp
  conn _ _ := 0
  conn_add _ _ _ _ := by simp
  conn_smul _ _ _ _ := by simp
  conn_leibniz _ _ _ _ := by simp [trivialDAlgebra]
  conn_d _ _ _ := by simp
  conn_act _ _ _ _ := by simp [trivialDAlgebra]
  conn_lie _ _ _ _ := by simp

/-- The Ω-complex underlying a `D_XΩ/X`-complex of the trivial `D_X`-algebra. -/
def ofDAlgebra (G : (trivialDAlgebra k A).OmegaComplex) : OmegaComplex k A where
  X := G.obj
  d := G.d
  d_d := G.d_d
  d_algebraMap i c x := by
    rw [G.d_smul, (KaehlerDifferential.D k A).map_algebraMap, map_zero, LinearMap.zero_apply,
      zero_add]
  order_le_one i a b x := by
    simp only [G.d_smul, map_smul, smul_add]
    rw [smul_comm b a]
    abel
  commutator_commutator i a x := by
    simp only [G.d_smul, add_sub_cancel_right]
    exact G.act_act i _ x

/-- `ofDAlgebra` is a left inverse of `toDAlgebra`. -/
theorem ofDAlgebra_toDAlgebra (F : OmegaComplex k A) : ofDAlgebra (toDAlgebra k A F) = F :=
  rfl

/-- `ofDAlgebra` is a right inverse of `toDAlgebra`. -/
theorem toDAlgebra_ofDAlgebra (G : (trivialDAlgebra k A).OmegaComplex) :
    toDAlgebra k A (ofDAlgebra G) = G := by
  have hact : (ofDAlgebra G).act = G.act := by
    funext n
    refine ext_D fun a => ?_
    ext m
    change (ofDAlgebra G).act n (KaehlerDifferential.D k A a) m = G.act n _ m
    rw [act_D]
    exact sub_eq_of_eq_add (G.d_smul n a m)
  have hconn : ∀ n ξ m, G.conn n ξ m = 0 := by
    intro n ξ m
    have hξ : ξ = 0 := by ext a; simpa using ξ.map_algebraMap a
    subst hξ
    have h := G.conn_add n 0 0 m
    simpa using h
  obtain ⟨obj, d, d_d, act, act_act, d_smul, d_act, conn, conn_add, conn_smul, conn_leibniz,
    conn_d, conn_act, conn_lie⟩ := G
  simp only [toDAlgebra, ofDAlgebra] at hact hconn ⊢
  congr 1
  funext n ξ; ext m; exact (hconn n ξ m).symm

/-- Agreement with `DAlgebra.OmegaComplex` (rt-def-d-x-x-complex-d-x-scheme): over `X = Spec k`
with the trivial `D_X`-algebra `A`, keeping the terms and `d`, with `da` acting by `[d, a]`
(`act_D`), is a bijection onto the `D_XΩ/X`-complexes on `Spec A`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem bijective_toDAlgebra : Function.Bijective (toDAlgebra k A) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ofDAlgebra, ofDAlgebra_toDAlgebra, toDAlgebra_ofDAlgebra⟩

end Algebra.OmegaComplex

namespace AlgebraicGeometry

open Algebra.OmegaComplex

section Site

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

variable (k A) in
/-- The site with one chart `Spec A` and only its identity. -/
abbrev oneChart : (Discrete PUnit.{1})ᵒᵖ ⥤ CommAlgCat.{u} k :=
  (Functor.const _).obj (CommAlgCat.of k A)

/-- Degenerate: if the chart is covered by the empty family (the empty stack), every term of
an Ω-complex on it is a subsingleton (the terms are sheaves).
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem subsingleton_of_empty_cover
    (G : OmegaComplex k (⊤ : GrothendieckTopology (Discrete PUnit.{1})) (oneChart k A))
    (i : ℤ) : Subsingleton ((G.obj ⟨⟨⟩⟩).X i) := by
  obtain ⟨t, -, ht⟩ := G.isSheaf i (⊥ : Sieve (⟨⟨⟩⟩ : Discrete PUnit.{1}))
    GrothendieckTopology.top_covering (fun _ _ hf => False.elim hf)
    (by intro _ _ _ _ _ _ _ h₁; exact False.elim h₁)
  exact ⟨fun x y =>
    (ht x fun _ _ hf => False.elim hf).trans (ht y fun _ _ hf => False.elim hf).symm⟩

end Site

/-- The two-chart site `0 ⟶ 1`, both charts `𝔸¹_ℚ`, identity transition. -/
abbrev twoCharts : (Fin 2)ᵒᵖ ⥤ CommAlgCat.{0} ℚ :=
  (Functor.const _).obj (CommAlgCat.of ℚ ℚ[X])

/-- A fixed Ω-complex on `𝔸¹_ℚ` on both charts, restrictions the identity. -/
def constantTwoCharts (F : Algebra.OmegaComplex ℚ ℚ[X]) :
    OmegaComplex ℚ (⊥ : GrothendieckTopology (Fin 2)) twoCharts where
  obj _ := F
  res _ := pushforwardIdInv F
  res_id _ _ _ := rfl
  res_comp _ _ _ _ := rfl
  res_universal _ G g :=
    ⟨g ≫ pushforwardIdHom G, Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      rfl)), fun _ hh => Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun α => (Hom.f α i).hom x) hh))⟩
  isSheaf _ := Presieve.isSheaf_bot

/-- Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem injective_res_twoCharts
    (G : OmegaComplex ℚ (⊥ : GrothendieckTopology (Fin 2)) twoCharts) (i : ℤ) :
    Function.Injective
      (Hom.f (G.res (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) i).hom :=
  injective_of_existsUnique (G.res (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    (G.res_universal (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) i

section Oracle

variable {k : Type u} [CommRing k] {𝒞 : Type*} [Category 𝒞] {J : GrothendieckTopology 𝒞}
  {O : 𝒞ᵒᵖ ⥤ CommAlgCat.{u} k}

/-- The Ω-complex on a chart `U`. -/
abbrev evalChart (U : 𝒞) : OmegaComplex k J O ⥤ Algebra.OmegaComplex k (O.obj (op U)) where
  obj F := F.obj U
  map α := OmegaComplex.Hom.app α U
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The restriction `F_U^i → F_V^i` on elements. -/
def OmegaComplex.resApply (F : OmegaComplex k J O) {U V : 𝒞} (f : V ⟶ U) (i : ℤ)
    (x : (F.obj U).X i) :
    (F.obj V).X i :=
  (Algebra.OmegaComplex.Hom.f (F.res f) i).hom x

/-- `res (g ≫ f) = res g ∘ res f` on elements. -/
theorem OmegaComplex.resApply_comp (F : OmegaComplex k J O) {U V W : 𝒞} (f : V ⟶ U)
    (g : W ⟶ V) (i : ℤ) (x : (F.obj U).X i) :
    F.resApply (g ≫ f) i x = F.resApply g i (F.resApply f i x) :=
  F.res_comp f g i x

/-- `res (𝟙 U) = id` on elements. -/
theorem OmegaComplex.resApply_id (F : OmegaComplex k J O) (U : 𝒞) (i : ℤ) (x : (F.obj U).X i) :
    F.resApply (𝟙 U) i x = x :=
  F.res_id U i x

/-- Test (Cartesian reading of BD p. 245), on any site with a terminal chart `T` (the global
chart of an affine `Y = Spec O(T)`; the transitions `O(T) → O(U)` are arbitrary): an Ω-complex
on `Y` is determined by its global chart, evaluation at `T` being full and faithful.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem full_and_faithful_evalChart {T : 𝒞} (hT : Limits.IsTerminal T) :
    (evalChart (J := J) (O := O) T).Full ∧ (evalChart (J := J) (O := O) T).Faithful := by
  refine ⟨⟨fun {F G} β => ?_⟩, ⟨fun {F G} α β hαβ => ?_⟩⟩
  · have hex := fun V => (F.res_universal (hT.from V) (G.obj V) (β ≫ G.res (hT.from V))).exists
    choose h hspec using hex
    have hel : ∀ V i (x : (F.obj T).X i),
        (Hom.f (h V) i).hom (F.resApply (hT.from V) i x) = G.resApply (hT.from V) i
          ((Hom.f β i).hom x) :=
      fun V i x => congrArg (fun α => (Hom.f α i).hom x) (hspec V)
    refine ⟨⟨h, fun {U V} f => ?_⟩, ?_⟩
    · obtain ⟨_, _, huniq⟩ := F.res_universal (hT.from U)
        ((pushforward (O.map f.op).hom).obj (G.obj V))
        (F.res (hT.from U) ≫ (pushforward _).map (F.res f ≫ (pushforward _).map (h V)))
      refine (huniq _ rfl).trans (huniq _ ?_).symm
      refine Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      have hf : f ≫ hT.from U = hT.from V := hT.hom_ext _ _
      change G.resApply f i ((Hom.f (h U) i).hom (F.resApply (hT.from U) i x)) =
        (Hom.f (h V) i).hom (F.resApply f i (F.resApply (hT.from U) i x))
      rw [hel, ← OmegaComplex.resApply_comp, ← OmegaComplex.resApply_comp, hf, hel]
    · obtain ⟨_, _, huniq⟩ := F.res_universal (hT.from T) (G.obj T) (β ≫ G.res (hT.from T))
      refine (huniq _ (hspec T)).trans (huniq β ?_).symm
      refine Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      have h1 : hT.from T = 𝟙 T := hT.hom_ext _ _
      change (Hom.f β i).hom (F.resApply (hT.from T) i x) = G.resApply (hT.from T) i
        ((Hom.f β i).hom x)
      rw [h1, OmegaComplex.resApply_id, OmegaComplex.resApply_id]
  · have hT' : OmegaComplex.Hom.app α T = OmegaComplex.Hom.app β T := hαβ
    refine OmegaComplex.Hom.ext (funext fun V => ?_)
    obtain ⟨_, _, huniq⟩ := F.res_universal (hT.from V) (G.obj V)
      (F.res (hT.from V) ≫ (pushforward _).map (OmegaComplex.Hom.app α V))
    refine (huniq _ rfl).trans (huniq _ ?_).symm
    beta_reduce
    rw [OmegaComplex.Hom.naturality α, OmegaComplex.Hom.naturality β, hT']

end Oracle

end AlgebraicGeometry

namespace Algebra.OmegaComplex

/-- The terms of `Ω^·(𝔸¹_ℚ)` as submodules of `ℚ[x]` (`Ω¹` trivialised by `dx`): all of
`ℚ[x]` in degrees `0` and `1`, zero elsewhere. -/
def deRhamSupport (i : ℤ) : Submodule ℚ[X] ℚ[X] := if i = 0 ∨ i = 1 then ⊤ else ⊥

/-- The de Rham differential `d/dx` in degree `0`, zero in every other degree. -/
def deRhamD (i : ℤ) : deRhamSupport i →+ deRhamSupport (i + 1) :=
  if h : i = 0 then
    { toFun := fun x => ⟨derivative x.1, by subst h; simp [deRhamSupport]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  else 0

/-- `d⁰ = d/dx`. -/
theorem deRhamD_zero_apply (x : deRhamSupport 0) : (deRhamD 0 x).1 = derivative x.1 := by
  simp [deRhamD]

/-- `dⁱ = 0` for `i ≠ 0`. -/
theorem deRhamD_of_ne {i : ℤ} (h : i ≠ 0) (x : deRhamSupport i) : deRhamD i x = 0 := by
  simp [deRhamD, h]

/-- The de Rham complex `Ω^·(𝔸¹_ℚ)`: `ℚ[x]` in degree `0`, `Ω¹ = ℚ[x] dx` in degree `1`, with
`d = d/dx` (a differential operator of order `1`), zero elsewhere; the DG algebra `Ω_Y` itself
as an Ω-complex on the smooth affine variety `Y = 𝔸¹_ℚ`, the basic Ω-complex of BD §7.2. -/
def deRham : OmegaComplex ℚ ℚ[X] where
  X i := ModuleCat.of ℚ[X] (deRhamSupport i)
  d := deRhamD
  d_d i x := by
    by_cases h : i = 0
    · subst h; exact deRhamD_of_ne (by norm_num) _
    · rw [deRhamD_of_ne h, map_zero]
  d_algebraMap i c x := by
    by_cases h : i = 0
    · subst h
      apply Subtype.ext
      rw [Submodule.coe_smul, deRhamD_zero_apply, deRhamD_zero_apply, Submodule.coe_smul]
      simp [Polynomial.algebraMap_eq]
    · simp [deRhamD_of_ne h]
  order_le_one i a b x := by
    by_cases h : i = 0
    · subst h
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, deRhamD_zero_apply,
        smul_eq_mul, derivative_mul, Submodule.coe_zero]
      ring
    · simp [deRhamD_of_ne h]
  commutator_commutator i a x := by
    by_cases h : i = 0
    · subst h; simp [deRhamD_of_ne (show (1 : ℤ) ≠ 0 by norm_num)]
    · simp [deRhamD_of_ne h]

/-- `Ω^·(𝔸¹_ℚ)` is not a complex of zero modules: `d(x) = 1 ≠ 0` in degree `0`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem deRham_d_X :
    Subtype.val (show deRhamSupport (0 + 1) from
      deRham.d 0 ⟨Polynomial.X, by simp [deRhamSupport]⟩) = 1 :=
  (deRhamD_zero_apply ⟨Polynomial.X, by simp [deRhamSupport]⟩).trans (by simp)

/-- The terms of `σ^{≥1} Ω^·(𝔸¹_ℚ) = Ω¹[-1]`: `ℚ[x] dx` in degree `1`, zero elsewhere. -/
def hodgeOneSupport (i : ℤ) : Submodule ℚ[X] ℚ[X] := if i = 1 then ⊤ else ⊥

/-- `σ^{≥1} Ω^· ⊆ Ω^·` termwise. -/
theorem hodgeOneSupport_le (i : ℤ) : hodgeOneSupport i ≤ deRhamSupport i := by
  unfold hodgeOneSupport deRhamSupport
  split_ifs <;> simp_all

/-- The stupid truncation `σ^{≥1} Ω^·(𝔸¹_ℚ) = Ω¹[-1]`, zero differential. -/
def hodgeOne : OmegaComplex ℚ ℚ[X] where
  X i := ModuleCat.of ℚ[X] (hodgeOneSupport i)
  d _ := 0
  d_d _ _ := rfl
  d_algebraMap _ _ _ := by simp
  order_le_one _ _ _ _ := by simp
  commutator_commutator _ _ _ := by simp

/-- `d` vanishes on `σ^{≥1} Ω^·`. -/
theorem deRhamD_inclusion (i : ℤ) (x : hodgeOneSupport i) :
    deRhamD i (Submodule.inclusion (hodgeOneSupport_le i) x) = 0 := by
  by_cases h : i = 0
  · subst h
    have hx : (x : ℚ[X]) = 0 := by simpa [hodgeOneSupport] using x.2
    apply Subtype.ext
    rw [deRhamD_zero_apply, Submodule.coe_inclusion, hx]
    simp
  · rw [deRhamD_of_ne h]

/-- The morphism of Ω-complexes `σ^{≥1} Ω^· ↪ Ω^·` on `𝔸¹_ℚ` (the first step of the Hodge
filtration): the identity of `Ω¹` in degree `1`, zero elsewhere. -/
def hodgeOneInclusion : hodgeOne ⟶ deRham :=
  ⟨fun i => ModuleCat.ofHom (Submodule.inclusion (hodgeOneSupport_le i)),
    fun i x => (map_zero _).trans (deRhamD_inclusion i x).symm⟩

/-- The inclusion `σ^{≥1} Ω^· ↪ Ω^·` is nonzero: it sends `dx ∈ Ω¹` to `dx`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem hodgeOneInclusion_one :
    Subtype.val (show deRhamSupport 1 from
      (Hom.f hodgeOneInclusion 1).hom ⟨1, by simp [hodgeOneSupport]⟩) = 1 :=
  rfl

/-- The Hodge inclusion `σ^{≥1} Ω^·(𝔸¹_ℚ) ↪ Ω^·(𝔸¹_ℚ)` stated as a term of the structure
`Algebra.OmegaComplex.Hom` itself (not through the category instance's `⟶`): in degree `1` the
identity of `Ω¹ = ℚ[x] dx`, zero elsewhere; it commutes with `d` since `d` kills `Ω¹`. -/
def hodgeOneHom : Hom hodgeOne deRham where
  f i := ModuleCat.ofHom (Submodule.inclusion (hodgeOneSupport_le i))
  comm i x := (map_zero _).trans (deRhamD_inclusion i x).symm

/-- `hodgeOneHom` is nonzero: it sends `dx ∈ Ω¹` to `dx`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem hodgeOneHom_one :
    Subtype.val (show deRhamSupport 1 from
      (hodgeOneHom.f 1).hom ⟨1, by simp [hodgeOneSupport]⟩) = 1 :=
  rfl

end Algebra.OmegaComplex

namespace AlgebraicGeometry

open Algebra.OmegaComplex

/-- A fixed Ω-complex on `𝔸¹_ℚ` on the one-chart site of the variety `𝔸¹_ℚ`,
restriction the identity. -/
def constantOneChart (F : Algebra.OmegaComplex ℚ ℚ[X]) :
    OmegaComplex ℚ (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (oneChart ℚ ℚ[X]) where
  obj _ := F
  res _ := pushforwardIdInv F
  res_id _ _ _ := rfl
  res_comp _ _ _ _ := rfl
  res_universal _ G g :=
    ⟨g ≫ pushforwardIdHom G, Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      rfl)), fun _ hh => Hom.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun α => (Hom.f α i).hom x) hh))⟩
  isSheaf _ := Presieve.isSheaf_bot

/-- The de Rham complex `Ω^·(𝔸¹_ℚ)` as an Ω-complex on the smooth variety `𝔸¹_ℚ` (a smooth
stack with trivial groupoid) read on its site with the single affine chart `𝔸¹_ℚ` (the
case of BD §7.3.1).
Degenerate (the trivial site `Discrete PUnit`, identity restriction): not a MODEL. -/
def deRhamOneChart :
    OmegaComplex ℚ (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (oneChart ℚ ℚ[X]) :=
  constantOneChart Algebra.OmegaComplex.deRham

/-- `σ^{≥1} Ω^·(𝔸¹_ℚ)` on the one-chart site of `𝔸¹_ℚ`. -/
def hodgeOneOneChart :
    OmegaComplex ℚ (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (oneChart ℚ ℚ[X]) :=
  constantOneChart Algebra.OmegaComplex.hodgeOne

/-- The morphism `σ^{≥1} Ω^· ↪ Ω^·` of Ω-complexes on the smooth variety `𝔸¹_ℚ`, chartwise the
Hodge inclusion `hodgeOneInclusion`.
Degenerate (the trivial site `Discrete PUnit`, identity restriction): not a MODEL. -/
def hodgeChartIncl : OmegaComplex.Hom hodgeOneOneChart deRhamOneChart where
  app _ := hodgeOneInclusion
  naturality _ := Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end AlgebraicGeometry

namespace AlgebraicGeometry

open Algebra.OmegaComplex

/-- The general-site form is false: for the `⊤` topology on the one-chart site of
`𝔸¹_ℚ`, evaluation at the (terminal) chart is not essentially surjective, since every term of a
stack-level Ω-complex is a subsingleton while `Ω^·(𝔸¹_ℚ)` has `ℚ[x]` in degree `0`.
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem not_essSurj_top :
    ¬ (evalChart (J := (⊤ : GrothendieckTopology (Discrete PUnit.{1})))
        (O := oneChart ℚ ℚ[X]) (⟨⟨⟩⟩ : Discrete PUnit.{1})).EssSurj := by
  intro h
  obtain ⟨G, ⟨e⟩⟩ := h.mem_essImage Algebra.OmegaComplex.deRham
  have hs := subsingleton_of_empty_cover G 0
  have hinj : Function.Injective (Hom.f e.inv 0).hom := by
    intro x y hxy
    have hx := congrArg (fun α => (Hom.f α 0).hom x) e.inv_hom_id
    have hy := congrArg (fun α => (Hom.f α 0).hom y) e.inv_hom_id
    change (Hom.f e.hom 0).hom ((Hom.f e.inv 0).hom x) = x at hx
    change (Hom.f e.hom 0).hom ((Hom.f e.inv 0).hom y) = y at hy
    rw [hxy] at hx
    exact hx.symm.trans hy
  have h01 := hinj (hs.elim ((Hom.f e.inv 0).hom 0) ((Hom.f e.inv 0).hom
    ⟨1, by simp [deRhamSupport]⟩))
  have := congrArg Subtype.val h01
  change ((0 : deRhamSupport 0) : ℚ[X]) = 1 at this
  exact zero_ne_one (α := ℚ[X]) (by simpa using this)

open Limits in
/-- Test in source form (BD §7.3.1, `Y = Spec A` on Mathlib's small affine Zariski site, chart
rings `O ≅ Γ(Spec A, -)`, terminal chart `T`): evaluation at `T` is full and faithful (the
essential surjectivity half is stated below, unproved).
Catalogue: rt-def-complex-smooth-algebraic-stack. -/
theorem full_and_faithful_evalChart_affineZariski {k : Type} [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] (O : (Spec (CommRingCat.of A)).AffineZariskiSiteᵒᵖ ⥤ CommAlgCat.{0} k)
    (_hO : O ⋙ forget₂ (CommAlgCat.{0} k) CommRingCat.{0} ≅
      (Scheme.AffineZariskiSite.toOpensFunctor (Spec (CommRingCat.of A))).op ⋙
        (Spec (CommRingCat.of A)).presheaf)
    (T : (Spec (CommRingCat.of A)).AffineZariskiSite) (hT : IsTerminal T) :
    (evalChart (J := Scheme.AffineZariskiSite.grothendieckTopology _) (O := O) T).Full ∧
      (evalChart (J := Scheme.AffineZariskiSite.grothendieckTopology _) (O := O) T).Faithful :=
  full_and_faithful_evalChart hT

end AlgebraicGeometry

