import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra
import Canon.CategoryTheory.Linear.DifferentialGraded.AInfinity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Module.ULift
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Monoidal.Functor

universe w v u

open CategoryTheory MonoidalCategory Limits Quiver

namespace CategoryTheory

namespace GradedLinearQuiver

variable {k : Type w} [CommRing k]

/-- The opposite graded quiver, `hom_{opp}(X, Y) = hom(Y, X)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def op (Q : GradedLinearQuiver.{w, u} k) : GradedLinearQuiver.{w, u} k where
  Obj := Q.Obj
  Hom X Y := Q.Hom Y X
  homDeg X Y := Q.homDeg Y X
  isInternal X Y := Q.isInternal Y X

/-- The tuple `(b_d, …, b₁)` of `Q` underlying a tuple `(b₁, …, b_d)` of `Q^opp`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def revPath {Q : GradedLinearQuiver.{w, u} k} {X : Q.Obj} :
    ∀ {Y : Q.Obj}, @Path Q.op.Obj _ X Y → Path Y X
  | _, .nil => .nil
  | Y, .cons (b := Z) p e => (Path.nil.cons (show Y ⟶ Z from e)).comp (revPath p)

/-- The Koszul sign exponent of reversing a tuple, `Σ_{p<q} (|b_p| - 1)(|b_q| - 1)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def revKoszul {Q : GradedLinearQuiver.{w, u} k} {X : Q.Obj} : ∀ {Y : Q.Obj}, Path X Y → ℤ
  | _, .nil => 0
  | _, .cons p e => revKoszul p + (pathDeg p - p.length) * (e.1 - 1)

open CochainComplex.HomComplex

variable (k) in
/-- The graded quiver of `Ch`: cochain complexes of `k`-modules, `homⁿ(X, Y)` the cochains of
degree `n`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def chainComplexes : GradedLinearQuiver.{w, max w (v + 1)} k where
  Obj := CochainComplex (ModuleCat.{v} k) ℤ
  Hom := fun X Y : CochainComplex (ModuleCat.{v} k) ℤ =>
    DirectSum ℤ fun n => ULift.{max w (v + 1)} (Cochain X Y n)
  homDeg := fun X Y n =>
    LinearMap.range (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n)
  isInternal := fun X Y => by
    let g := DirectSum.lmap fun n =>
      (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n).rangeRestrict
    have h₁ : g ∘ₗ DirectSum.coeLinearMap _ = LinearMap.id := by
      refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun y => ?_
      obtain ⟨y, hy⟩ := y
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, DirectSum.lmap_lof, g]
      rfl
    have h₂ : DirectSum.coeLinearMap _ ∘ₗ g = LinearMap.id :=
      DirectSum.linearMap_ext k fun n => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof, g]
        rfl
    exact ⟨Function.LeftInverse.injective (g := g) fun y => LinearMap.congr_fun h₁ y,
      Function.RightInverse.surjective (g := g) fun x => LinearMap.congr_fun h₂ x⟩

/-- The element of `hom(X, Y)` in `Ch` given by a cochain of degree `n`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def chainHom {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c : Cochain X Y n) :
    (chainComplexes.{w, v} k).Hom X Y :=
  DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n (ULift.up c)

/-- The homogeneous arrow of `Ch` given by a cochain of degree `n`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def chainArrow {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c : Cochain X Y n) :
    @Quiver.Hom (chainComplexes.{w, v} k).Obj _ X Y :=
  ⟨n, chainHom c, LinearMap.mem_range_self
    (DirectSum.lof k ℤ (fun n => ULift.{max w (v + 1)} (Cochain X Y n)) n) (ULift.up c)⟩

/-- `μ¹` of `Ch`: `μ¹(a) = (-1)^{|a|} δa`, `δ` Mathlib's differential `da - (-1)^{|a|} ad`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def chainMu1 {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c : Cochain X Y n) (m : ℤ) :
    Cochain X Y m :=
  n.negOnePow • δ n m c

/-- `μ²` of `Ch`: `μ²(a₂, a₁) = (-1)^{|a₁|} a₂ ∘ a₁` (`c₁.comp c₂` is `a₂ ∘ a₁`, `a₁ = c₁`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def chainMu2 {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ n₁₂ : ℤ} (c₁ : Cochain X Y n₁)
    (c₂ : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) : Cochain X Z n₁₂ :=
  n₁.negOnePow • c₁.comp c₂ h

end GradedLinearQuiver

open GradedLinearQuiver CochainComplex.HomComplex

namespace AInfinityCategory

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}

/-- `B` is `A^opp`: `μ^d_B(b₁, …, b_d) = (-1)^{Σ_{p<q} ‖b_p‖‖b_q‖ + d - 1} μ^d_A(b_d, …, b₁)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def IsOpposite (A : AInfinityCategory Q) (B : AInfinityCategory Q.op) : Prop :=
  ∀ {X Y : Q.Obj} (p : @Path Q.op.Obj _ X Y),
    B.μ p = ((revKoszul (Q := Q.op) p + p.length - 1).negOnePow : ℤ) • A.μ (revPath p)

/-- `B` is the dg category `Ch` as an A∞-category: `μ¹`, `μ²` are `chainMu1`, `chainMu2` and
`μ^d = 0` for `d ≥ 3`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def IsChainComplexes (B : AInfinityCategory (chainComplexes.{w, v} k)) : Prop :=
  (∀ {X Y : CochainComplex (ModuleCat.{v} k) ℤ} {n : ℤ} (c : Cochain X Y n),
    B.μ (Path.nil.cons (chainArrow c)) = chainHom (chainMu1 c (n + 1))) ∧
  (∀ {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ : ℤ} (c₁ : Cochain X Y n₁)
    (c₂ : Cochain Y Z n₂), B.μ ((Path.nil.cons (chainArrow c₁)).cons (chainArrow c₂)) =
      chainHom (chainMu2 c₁ c₂ rfl)) ∧ B.IsDG

end AInfinityCategory

/-- An A∞-module over `A`: an A∞-functor `A^opp → Ch`, with `A^opp` and `Ch` A∞-categories whose
operations are pinned by `IsOpposite` and `IsChainComplexes`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
structure AInfinityModule {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}
    (A : AInfinityCategory Q) where
  /-- `A^opp`. -/
  opp : AInfinityCategory Q.op
  isOpposite : A.IsOpposite opp
  /-- `Ch`. -/
  ch : AInfinityCategory (chainComplexes.{w, v} k)
  isChainComplexes : ch.IsChainComplexes
  /-- The A∞-functor `A^opp → Ch`. -/
  functor : AInfinityFunctor opp ch

namespace AInfinityModule

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k} {A : AInfinityCategory Q}

/-- The pre-module homomorphisms `M → N` of degree `g` (Seidel (1j), `mod(A) = fun(A^opp, Ch)`):
families `T^d`, `d ≥ 0`, of multilinear maps sending a tuple `(b₁, …, b_d)` of `A^opp` from `X`
to `Y` to a morphism `M(X) → N(Y)` of `Ch` of degree `g + Σ|b_i| - d`; in Seidel's module
notation `t^{d+1}(m, a_d, …, a₁) = T^d(a_d, …, a₁)(m)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def preModuleHom (M N : AInfinityModule.{w, v} A) (g : ℤ) :
    Submodule k (∀ (X Y : Q.op.Obj), Path X Y →
      (chainComplexes.{w, v} k).Hom (M.functor.obj X) (N.functor.obj Y)) where
  carrier := {T | (∀ (X Y : Q.op.Obj) (p : Path X Y),
      T X Y p ∈ (chainComplexes.{w, v} k).homDeg _ _ (g + pathDeg p - p.length)) ∧
    (∀ {X Y Z W : Q.op.Obj} {n : ℤ} (p : Path X Y) (f f' : Q.op.homDeg Y Z n) (s : Path Z W),
      T X W ((p.cons ⟨n, f + f'⟩).comp s) =
        T X W ((p.cons ⟨n, f⟩).comp s) + T X W ((p.cons ⟨n, f'⟩).comp s)) ∧
    ∀ {X Y Z W : Q.op.Obj} {n : ℤ} (p : Path X Y) (c : k) (f : Q.op.homDeg Y Z n)
      (s : Path Z W), T X W ((p.cons ⟨n, c • f⟩).comp s) = c • T X W ((p.cons ⟨n, f⟩).comp s)}
  add_mem' {T T'} hT hT' :=
    ⟨fun X Y p => add_mem (hT.1 X Y p) (hT'.1 X Y p), fun p f f' s => by
      simp only [Pi.add_apply, hT.2.1 p f f' s, hT'.2.1 p f f' s]
      abel,
     fun p c f s => by simp only [Pi.add_apply, hT.2.2 p c f s, hT'.2.2 p c f s, smul_add]⟩
  zero_mem' := ⟨fun _ _ _ => zero_mem _, fun _ _ _ _ => (add_zero 0).symm,
    fun _ c _ _ => (smul_zero c).symm⟩
  smul_mem' c {T} hT :=
    ⟨fun X Y p => Submodule.smul_mem _ c (hT.1 X Y p), fun p f f' s => by
      simp only [Pi.smul_apply, hT.2.1 p f f' s, smul_add],
     fun p c' f s => by simp only [Pi.smul_apply, hT.2.2 p c' f s, smul_comm c c']⟩

/-- The homogeneous arrow `T(b₁, …, b_d)` of `Ch`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def preModuleArrow {M N : AInfinityModule.{w, v} A} {g : ℤ} (T : preModuleHom M N g)
    {X Y : Q.op.Obj} (p : Path X Y) :
    @Quiver.Hom (chainComplexes.{w, v} k).Obj _ (M.functor.obj X) (N.functor.obj Y) :=
  ⟨_, T.1 X Y p, T.2.1 X Y p⟩

/-- The homogeneous arrow `F^d(b₁, …, b_d)` of `Ch`, `F` the A∞-functor of the module.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def mapArrow (M : AInfinityModule.{w, v} A) {X Y : Q.op.Obj} (p : Path X Y) :
    @Quiver.Hom (chainComplexes.{w, v} k).Obj _ (M.functor.obj X) (M.functor.obj Y) :=
  ⟨_, M.functor.map p, M.functor.map_mem p⟩

/-- The differential of `mod(A)` on a pre-module homomorphism `T` of degree `g`: Seidel's `μ¹` of
`fun(A^opp, Ch)`, in which only `μ¹_Ch`, `μ²_Ch` occur (`Ch` is dg),
`(μ¹T)(b) = μ¹_Ch(T(b)) + Σ μ²_Ch(F_N(b_{>n}), T(b_{≤n}))
  + Σ (-1)^{(g - 1)(Σ_{i≤n} |b_i| - n)} μ²_Ch(T(b_{>n}), F_M(b_{≤n}))
  - Σ (-1)^{✠ + g - 1} T(…, μ_{A^opp}(…), …)`, the operations of `Ch` those of `N`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def preMu1 {M N : AInfinityModule.{w, v} A} {g : ℤ} (T : preModuleHom M N g) :
    ∀ (X Y : Q.op.Obj), Path X Y →
      (chainComplexes.{w, v} k).Hom (M.functor.obj X) (N.functor.obj Y) := fun X Y p =>
  N.ch.μ (Path.nil.cons (preModuleArrow T p)) +
    ((splits p).map fun a =>
      N.ch.μ ((Path.nil.cons (preModuleArrow T a.2.1)).cons (N.mapArrow a.2.2))).sum +
    ((splits p).map fun a => (((g - 1) * (pathDeg a.2.1 - a.2.1.length)).negOnePow : ℤ) •
      N.ch.μ ((Path.nil.cons (M.mapArrow a.2.1)).cons (preModuleArrow T a.2.2))).sum +
    (g.negOnePow : ℤ) • insertionSum (fun q => ⟨_, M.opp.μ q, M.opp.μ_mem q⟩) (T.1 X Y) p

/-- The composition of `mod(A)`: Seidel's `μ²` of `fun(A^opp, Ch)` (`Ch` dg),
`μ²(T₂, T₁)(b) = Σ_n (-1)^{(|T₂| - 1)(Σ_{i≤n} |b_i| - n)} μ²_Ch(T₂(b_{>n}), T₁(b_{≤n}))`, the
operations of `Ch` those of `M₂`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def preMu2 {M₀ M₁ M₂ : AInfinityModule.{w, v} A} {g₁ g₂ : ℤ} (T₁ : preModuleHom M₀ M₁ g₁)
    (T₂ : preModuleHom M₁ M₂ g₂) : ∀ (X Y : Q.op.Obj), Path X Y →
      (chainComplexes.{w, v} k).Hom (M₀.functor.obj X) (M₂.functor.obj Y) := fun _ _ p =>
  ((splits p).map fun a => (((g₂ - 1) * (pathDeg a.2.1 - a.2.1.length)).negOnePow : ℤ) •
    M₂.ch.μ ((Path.nil.cons (preModuleArrow T₁ a.2.1)).cons (preModuleArrow T₂ a.2.2))).sum

end AInfinityModule

namespace GradedLinearQuiver

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}

/-- The graded quiver of `mod(A)`: A∞-modules over `A`, `homᵍ(M, N)` the pre-module
homomorphisms of degree `g`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def modules (A : AInfinityCategory Q) : GradedLinearQuiver.{w, max w u (v + 1)} k where
  Obj := AInfinityModule.{w, v} A
  Hom M N := DirectSum ℤ fun g => AInfinityModule.preModuleHom M N g
  homDeg M N g :=
    LinearMap.range (DirectSum.lof k ℤ (fun g => AInfinityModule.preModuleHom M N g) g)
  isInternal M N := by
    let g := DirectSum.lmap fun n =>
      (DirectSum.lof k ℤ (fun g => AInfinityModule.preModuleHom M N g) n).rangeRestrict
    have h₁ : g ∘ₗ DirectSum.coeLinearMap _ = LinearMap.id := by
      refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun y => ?_
      obtain ⟨y, hy⟩ := y
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, DirectSum.lmap_lof, g]
      rfl
    have h₂ : DirectSum.coeLinearMap _ ∘ₗ g = LinearMap.id :=
      DirectSum.linearMap_ext k fun n => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof, g]
        rfl
    exact ⟨Function.LeftInverse.injective (g := g) fun y => LinearMap.congr_fun h₁ y,
      Function.RightInverse.surjective (g := g) fun x => LinearMap.congr_fun h₂ x⟩

end GradedLinearQuiver

/-- The homogeneous arrow of `mod(A)` given by a pre-module homomorphism of degree `g`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def AInfinityModule.moduleArrow {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}
    {A : AInfinityCategory Q} {M N : AInfinityModule.{w, v} A} {g : ℤ}
    (T : AInfinityModule.preModuleHom M N g) : @Quiver.Hom (modules.{w, v} A).Obj _ M N :=
  ⟨g, DirectSum.lof k ℤ (fun g => AInfinityModule.preModuleHom M N g) g T,
    LinearMap.mem_range_self (DirectSum.lof k ℤ (fun g => AInfinityModule.preModuleHom M N g) g) T⟩

namespace AInfinityCategory

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}

open AInfinityModule in
/-- `B` is `mod(A)`: `μ¹` is the differential `preMu1`, `μ²` the composition `preMu2` (Seidel's
signs), and `μ^d = 0` for `d ≥ 3`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §2.2,
unnumbered (prose, p. 9).
Catalogue: rt-def-infinity-module. -/
def IsModuleCategory (A : AInfinityCategory Q) (B : AInfinityCategory (modules.{w, v} A)) : Prop :=
  (∀ {M N : AInfinityModule.{w, v} A} {g : ℤ} (T : preModuleHom M N g),
    (DirectSum.component k ℤ (fun g => preModuleHom M N g) (g + 1)
      (B.μ (Path.nil.cons (moduleArrow T))) : ∀ (X Y : Q.op.Obj), Path X Y → _) = preMu1 T) ∧
  (∀ {M₀ M₁ M₂ : AInfinityModule.{w, v} A} {g₁ g₂ : ℤ} (T₁ : preModuleHom M₀ M₁ g₁)
    (T₂ : preModuleHom M₁ M₂ g₂),
    (DirectSum.component k ℤ (fun g => preModuleHom M₀ M₂ g) (g₁ + g₂)
      (B.μ ((Path.nil.cons (moduleArrow T₁)).cons (moduleArrow T₂))) :
        ∀ (X Y : Q.op.Obj), Path X Y → _) = preMu2 T₁ T₂) ∧ B.IsDG

end AInfinityCategory

end CategoryTheory

namespace SSet.MonoidalData

variable {C : SSet.{u}} {μ : MonoidalData C} {σ : μ.SymmetricData}

/-- The interior multiplication of an E2-algebra `A ∈ E1-Alg(E1-Alg)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.2, unnumbered.
Catalogue: rt-def-interior-exterior-multiplication-e2-algebra. -/
def E2Algebra.interiorMul (A : μ.E2Algebra σ) : Edge (μ.tensor.app _ (A.int.X, A.int.X)) A.int.X :=
  A.int.mul

/-- The exterior multiplication: the multiplication of the image of `A` under
`E1-Alg(E1-Alg) → E1-Alg(Vect)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.2, unnumbered.
Catalogue: rt-def-interior-exterior-multiplication-e2-algebra. -/
def E2Algebra.exteriorMul (A : μ.E2Algebra σ) : Edge (μ.tensor.app _ (A.ext.X, A.ext.X)) A.ext.X :=
  A.ext.mul

/-- The underlying E1-algebra of `A`: forgetting down to the interior multiplication.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.2, unnumbered.
Catalogue: rt-def-interior-exterior-multiplication-e2-algebra. -/
abbrev E2Algebra.toE1Algebra (A : μ.E2Algebra σ) : μ.E1Algebra σ := A.int

/-- `A-mod`: left modules for `A` as an E1-algebra via the interior multiplication.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.2, unnumbered.
Catalogue: rt-def-interior-exterior-multiplication-e2-algebra. -/
abbrev E2Algebra.Mod (A : μ.E2Algebra σ) : Type _ :=
  ModuleCategory.{w} μ A.toE1Algebra.toAlgebraObject

/-- `A^{ext-op}`, the E2-algebra with the exterior multiplication reversed.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.3, unnumbered.
Catalogue: rt-def-opposite-e2-algebras-int-op-ext-op-op. -/
def E2Algebra.extOp (A : μ.E2Algebra σ) : μ.E2Algebra σ where
  int := A.int
  ext := A.ext.op
  ext_X := A.ext_X
  ext_one := A.ext_one
  interchange m n hm hn := A.interchange m n hm hn.symm

/-- `A^{op}`: with the orientation of `S¹` fixed, `A^{int-op}` (`≃ A^{ext-op}` by Dunn additivity).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §E.1.3, unnumbered.
Catalogue: rt-def-opposite-e2-algebras-int-op-ext-op-op. -/
abbrev E2Algebra.op (A : μ.E2Algebra σ) : μ.E2Algebra σ := A.intOp

end SSet.MonoidalData

namespace CategoryTheory.Functor

variable {O O' A : Type*} [Category O] [Category O'] [Category A] [MonoidalCategory O]
  [MonoidalCategory O'] [MonoidalCategory A] (F : O ⥤ O') [F.OplaxMonoidal]

/-- The tensor-product functor `O/o₁' × O/o₂' → O/(o₁' ⊗ o₂')`, `(o₁, o₂) ↦ o₁ ⊗ o₂` with
`F(o₁ ⊗ o₂) → F o₁ ⊗ F o₂ → o₁' ⊗ o₂'`.
See more: AGKRRV, Local systems with restricted variation and geometric Langlands, §B.1.4, unnumbered.
Catalogue: rt-not-explicit-structure-map-operadic-left-kan-extension. -/
@[simps]
def costructuredArrowTensor (o₁ o₂ : O') :
    CostructuredArrow F o₁ × CostructuredArrow F o₂ ⥤ CostructuredArrow F (o₁ ⊗ o₂) where
  obj i := CostructuredArrow.mk (OplaxMonoidal.δ F i.1.left i.2.left ≫ (i.1.hom ⊗ₘ i.2.hom))
  map f := CostructuredArrow.homMk (f.1.left ⊗ₘ f.2.left) (by
    simp only [CostructuredArrow.mk_hom_eq_self]
    rw [← OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, CostructuredArrow.w,
      CostructuredArrow.w])

variable (Φ : O ⥤ A) [Φ.LaxMonoidal] [F.HasPointwiseLeftKanExtension Φ]
  [∀ (o : O') (a : A), PreservesColimit (CostructuredArrow.proj F o ⋙ Φ) (tensorLeft a)]
  [∀ (o : O') (a : A), PreservesColimit (CostructuredArrow.proj F o ⋙ Φ) (tensorRight a)]

/-- For `i = (o₁, F o₁ → o₁')`, the map `Φ o₁ ⊗ LKE_F Φ (o₂') → LKE_F Φ (o₁' ⊗ o₂')`
which on `Φ o₁ ⊗ Φ o₂` is `μ_Φ` followed by the insertion at `costructuredArrowTensor`.
See more: AGKRRV, Local systems with restricted variation and geometric Langlands, §B.1.4, unnumbered.
Catalogue: rt-not-explicit-structure-map-operadic-left-kan-extension. -/
noncomputable def lkeTensorMapAux (o₁ o₂ : O') (i : CostructuredArrow F o₁) :
    Φ.obj i.left ⊗ (F.pointwiseLeftKanExtension Φ).obj o₂ ⟶
      (F.pointwiseLeftKanExtension Φ).obj (o₁ ⊗ o₂) :=
  (isColimitOfPreserves (tensorLeft (Φ.obj i.left))
    (colimit.isColimit (CostructuredArrow.proj F o₂ ⋙ Φ))).desc
    { pt := _
      ι :=
        { app := fun j => LaxMonoidal.μ Φ i.left j.left ≫
            colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
              ((costructuredArrowTensor F o₁ o₂).obj (i, j))
          naturality := fun j j' g => by
            have hw : Φ.map (i.left ◁ g.left) ≫ colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
                ((costructuredArrowTensor F o₁ o₂).obj (i, j')) =
                  colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
                    ((costructuredArrowTensor F o₁ o₂).obj (i, j)) := by
              rw [← id_tensorHom]
              exact colimit.w (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
                ((costructuredArrowTensor F o₁ o₂).map (X := (i, j)) (Y := (i, j')) (𝟙 i, g))
            exact (LaxMonoidal.μ_natural_right_assoc Φ i.left g.left _).trans
              ((congrArg (LaxMonoidal.μ Φ i.left j.left ≫ ·) hw).trans
                (Category.comp_id _).symm) } }

/-- The lax monoidal structure map `LKE_F Φ (o₁') ⊗ LKE_F Φ (o₂') → LKE_F Φ (o₁' ⊗ o₂')`: on the
summand `Φ o₁ ⊗ Φ o₂` of `colim Φ ⊗ colim Φ` (`⊗` commuting with colimits in each variable) it
is `μ_Φ` followed by the insertion at `costructuredArrowTensor`.
See more: AGKRRV, Local systems with restricted variation and geometric Langlands, §B.1.4, unnumbered.
Catalogue: rt-not-explicit-structure-map-operadic-left-kan-extension. -/
noncomputable def lkeTensorMap (o₁ o₂ : O') :
    (F.pointwiseLeftKanExtension Φ).obj o₁ ⊗ (F.pointwiseLeftKanExtension Φ).obj o₂ ⟶
      (F.pointwiseLeftKanExtension Φ).obj (o₁ ⊗ o₂) :=
  (isColimitOfPreserves (tensorRight _) (colimit.isColimit (CostructuredArrow.proj F o₁ ⋙ Φ))).desc
    { pt := _
      ι :=
        { app := fun i => lkeTensorMapAux F Φ o₁ o₂ i
          naturality := fun i i' f => by
            refine (isColimitOfPreserves (tensorLeft (Φ.obj i.left))
              (colimit.isColimit (CostructuredArrow.proj F o₂ ⋙ Φ))).hom_ext fun j => ?_
            have hfac : ∀ (i : CostructuredArrow F o₁) (j : CostructuredArrow F o₂),
                Φ.obj i.left ◁ colimit.ι (CostructuredArrow.proj F o₂ ⋙ Φ) j ≫
                    lkeTensorMapAux F Φ o₁ o₂ i = LaxMonoidal.μ Φ i.left j.left ≫
                  colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
                    ((costructuredArrowTensor F o₁ o₂).obj (i, j)) :=
              fun i j => (isColimitOfPreserves (tensorLeft (Φ.obj i.left))
                (colimit.isColimit (CostructuredArrow.proj F o₂ ⋙ Φ))).fac _ j
            have hw : Φ.map (f.left ▷ j.left) ≫ colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
                ((costructuredArrowTensor F o₁ o₂).obj (i', j)) =
                  colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
                    ((costructuredArrowTensor F o₁ o₂).obj (i, j)) := by
              rw [← tensorHom_id]
              exact colimit.w (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
                ((costructuredArrowTensor F o₁ o₂).map (X := (i, j)) (Y := (i', j)) (f, 𝟙 j))
            exact (whisker_exchange_assoc (Φ.map f.left) (colimit.ι _ j) _).trans
              ((congrArg (Φ.map f.left ▷ Φ.obj j.left ≫ ·) (hfac i' j)).trans
                ((LaxMonoidal.μ_natural_left_assoc Φ f.left j.left _).trans
                  ((congrArg (LaxMonoidal.μ Φ i.left j.left ≫ ·) hw).trans
                    ((hfac i j).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))))) } }

end CategoryTheory.Functor
