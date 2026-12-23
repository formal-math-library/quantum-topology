/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Internal/Types/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Unit
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon.Widening.EilenbergMacLane
import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.IdempotentTransformation
import Canon.Lemmas.InfinityCat.Presentable.FullInclusionAdjoint
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.GroupTheory.Submonoid.Center
import Mathlib.Data.Matrix.Mul
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite TensorProduct

noncomputable section

namespace QuasicategoryOperadUnitSanity

/-- In a nonunital ring a two-sided identity, if it exists, is unique.
Catalogue: qt-def-rng-nonunital-ring. -/
theorem nonUnitalRing_identity_unique {A : Type*} [NonUnitalRing A] (e e' : A)
    (he : ∀ a, e * a = a ∧ a * e = a) (he' : ∀ a, e' * a = a ∧ a * e' = a) : e = e' :=
  (he' e).2.symm.trans (he e').1

/-- Agreement: a unital module is a nonunital module acting by its scalar multiplication.
Catalogue: qt-def-nonunital-module. -/
theorem nonUnitalLeftModule_of_module (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    (r : R) (m : M) :
    ((Module.toAddMonoidEnd R M : R →ₙ+* AddMonoid.End M) : NonUnitalLeftModule R M) r m =
      r • m := rfl

/-- Source's remark: the zero action is a nonunital `ℤ`-module on `ℤ` where `1` does not act by
the identity. Catalogue: qt-def-nonunital-module. -/
theorem nonUnitalLeftModule_unit_not_identity : ∃ ρ : NonUnitalLeftModule ℤ ℤ, ρ 1 ≠ 1 :=
  ⟨0, fun h => by
    have := congrArg (fun f : AddMonoid.End ℤ => f 1) h
    simp at this⟩

/-- Non-instance: the bilinear but non-associative action `a · m = 2am` is not a nonunital module.
Catalogue: qt-def-nonunital-module. -/
theorem nonUnitalLeftModule_not_double :
    ¬ ∃ ρ : NonUnitalLeftModule ℤ ℤ, ∀ a m, ρ a m = 2 * a * m := by
  rintro ⟨ρ, h⟩
  have h1 : ρ (1 * 1) 1 = ρ 1 (ρ 1 1) := by rw [map_mul]; rfl
  simp only [h] at h1
  norm_num at h1

/-- The map `⟨2⟩ → ⟨1⟩` defining the multiplication is active: both points go to `1`.
Catalogue: qt-con-multiplication-map-and-forgetful-functor-for-a-commutative-m. -/
theorem activeToOne_two_apply : (FinBasedSet.activeToOne 2).hom.hom.toFun (some 0) = some 0 ∧
    (FinBasedSet.activeToOne 2).hom.hom.toFun (some 1) = some 0 ∧
    (FinBasedSet.activeToOne 2).hom.hom.toFun none = none := by decide

/-- The multiplication of the universal diagram `N(Fin_*) → N(Fin_*)` is the edge of `⟨2⟩ → ⟨1⟩`.
Catalogue: qt-con-multiplication-map-and-forgetful-functor-for-a-commutative-m. -/
theorem segalMultiplication_id :
    (SSet.segalMultiplication (𝟙 (nerve (AsSmall.{0} FinBasedSet.Skel)))).edge =
      ComposableArrows.mk₁ (AsSmall.up.map (FinBasedSet.activeToOne 2)) := rfl

/-- The forgetful functor evaluates a commutative monoid object at `⟨1⟩`.
Catalogue: qt-con-multiplication-map-and-forgetful-functor-for-a-commutative-m. -/
theorem commMonoidForget_app {X : SSet.{0}} (F : (SSet.commMonoidObjects X : SSet.{0}) _⦋0⦌) :
    (SSet.commMonoidForget X).app _ F = ((ihom.ev _).app X).app _
      ((SSet.const (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))).app _
        F.1, F.1) := rfl

/-- Evaluating `Fun(K, Y)` at `a` sends a vertex `w` to the value at `a` of its functor.
Catalogue: qt-con-multiplication-map-and-forgetful-functor-for-a-commutative-m. -/
theorem ev_const {K Y : SSet.{u}} (a : K _⦋0⦌) (w : ((ihom K).obj Y) _⦋0⦌) :
    ((ihom.ev K).app Y).app _ ((SSet.const a).app _ w, w) = (SSet.homOfVertex w).app _ a := by
  rw [SSet.homOfVertex, uncurry_eq]
  simp
  change _ = ((ihom.ev K).app Y).app _ ((lift (𝟙 K) (SSet.const w)).app _ a)
  congr 1
  refine Prod.ext rfl ?_
  change w = ((ihom K).obj Y).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- `CMon(X) → X` sends a commutative monoid object `F` to its underlying object `F⟨1⟩`.
Catalogue: qt-con-multiplication-map-and-forgetful-functor-for-a-commutative-m. -/
theorem commMonoidForget_app_eq_segalUnderlying {X : SSet.{0}}
    (F : (SSet.commMonoidObjects X : SSet.{0}) _⦋0⦌) :
    (SSet.commMonoidForget X).app _ F = SSet.segalUnderlying (SSet.homOfVertex F.1) := by
  change ((ihom.ev _).app X).app _ ((SSet.const _).app _ F.1, F.1) = _
  exact ev_const _ _

section Center

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]

/-- Degenerate (`E_∞`) case: a commutative monoid is its own centre via `id`.
Catalogue: qt-con-center-of-an-ek-algebra. -/
theorem isCenter_id_of_comm (A : D) [MonObj A] [IsCommMonObj A] : MonObj.IsCenter (𝟙 A) where
  isMonHom := inferInstance
  central := by simp [MonObj.IsCentral, IsCommMonObj.mul_comm]
  lift := fun W _ φ hφ _ =>
    ⟨φ, ⟨hφ, Category.comp_id φ⟩, fun ψ h => (Category.comp_id ψ).symm.trans h.2⟩

/-- Non-instance: `id_A` is central only when `A` is commutative.
Catalogue: qt-con-center-of-an-ek-algebra. -/
theorem isCommMonObj_of_isCentral_id (A : D) [MonObj A] (h : MonObj.IsCentral (𝟙 A)) :
    IsCommMonObj A :=
  ⟨by simpa [MonObj.IsCentral] using h.symm⟩

end Center

/-- The leg `α` lies over `[0] ≃ {0} ↪ [1]`.
Catalogue: qt-con-endomorphism-category-of-an-object. -/
theorem enrichedSpanShape_fst :
    ((SSet.enrichedSpanShape.map WalkingSpan.Hom.fst).2.unop.toOrderHom 0 : ℕ) = 0 := rfl

/-- The inert leg `β` lies over `[0] ≃ {1} ↪ [1]`.
Catalogue: qt-con-endomorphism-category-of-an-object. -/
theorem enrichedSpanShape_snd :
    ((SSet.enrichedSpanShape.map WalkingSpan.Hom.snd).2.unop.toOrderHom 0 : ℕ) = 1 := rfl

/-- Evaluation `Fun_S(A, C) → C` at `a` sends a vertex to the value of its functor at `a`.
Catalogue: qt-con-endomorphism-category-of-an-object. -/
theorem eval_fst_app {A S C : SSet.{u}} (f : A ⟶ S) (q : C ⟶ S) (a : A _⦋0⦌)
    (v : (SSet.relativeFunctorSpace f q) _⦋0⦌) :
    (SSet.relativeFunctorSpace.eval f q a ≫ pullback.fst _ _).app _ v =
      (SSet.relativeFunctorSpace.toHom v).app _ a := by
  rw [SSet.relativeFunctorSpace.eval, pullback.lift_fst]
  exact ev_const a _

/-- A vertex of `A ×_{M × M} {(m, m)}` lies over `m` in both factors.
Catalogue: qt-con-endomorphism-category-of-an-object. -/
theorem pullback_lift_const {A M : SSet.{u}} (f₁ f₂ : A ⟶ M) (m : M _⦋0⦌)
    (c : (pullback (lift f₁ f₂) (lift (SSet.const (X := Δ[0]) m) (SSet.const m))) _⦋0⦌) :
    f₁.app _ ((pullback.fst (lift f₁ f₂) _).app _ c) = m ∧
      f₂.app _ ((pullback.fst (lift f₁ f₂) _).app _ c) = m := by
  have h := pullback.condition (f := lift f₁ f₂)
    (g := lift (SSet.const (X := Δ[0]) m) (SSet.const m))
  have h₁ := congrArg (fun φ => (φ ≫ fst M M).app _ c) h
  have h₂ := congrArg (fun φ => (φ ≫ snd M M).app _ c) h
  simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩ <;>
  · change M.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op m = m
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]

/-- A vertex of `C[m]` is a span `m ← X → m`: its diagram sends both `left` and `right` to `m`.
Catalogue: qt-con-endomorphism-category-of-an-object. -/
theorem endomorphismCategory_eval {M : SSet.{u}}
    (p : M ⟶ SSet.uliftFunctor.obj (nerve (Fin 2 × SimplexCategoryᵒᵖ))) (m : M _⦋0⦌)
    (c : (SSet.endomorphismCategory p m) _⦋0⦌) :
    let v := (pullback.fst _ _ : SSet.endomorphismCategory p m ⟶ SSet.enrichedMorphisms p).app _ c
    (SSet.relativeFunctorSpace.toHom v.1).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm WalkingSpan.left)) = m ∧
      (SSet.relativeFunctorSpace.toHom v.1).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm WalkingSpan.right)) = m := by
  obtain ⟨h₁, h₂⟩ := pullback_lift_const _ _ m c
  exact ⟨(eval_fst_app _ _ _ _).symm.trans h₁, (eval_fst_app _ _ _ _).symm.trans h₂⟩

/-- The multiplication of the fibre on pure tensors: `x ⊗ y ↦ g(y) • x`.
Catalogue: qt-con-explicit-formula-for-the-multiplication-on-the-fiber-of-a-sq. -/
theorem squareZeroFiberMul_tmul {A I : Type*} [CommRing A] [AddCommGroup I] [Module A I]
    (g : I →ₗ[A] A) (x y : I) : LinearMap.squareZeroFiberMul g (x ⊗ₜ y) = g y • x := by
  simp [LinearMap.squareZeroFiberMul]

/-- For the trivial square-zero extension `ℤ ⊕ ℤ → ℤ` (`I → A` zero) the formula is the
multiplication of `ℤ ⊕ ℤ` on the fibre.
Catalogue: qt-con-explicit-formula-for-the-multiplication-on-the-fiber-of-a-sq. -/
theorem trivSqZeroExt_inr_mul (x y : ℤ) :
    (TrivSqZeroExt.inr x : TrivSqZeroExt ℤ ℤ) * TrivSqZeroExt.inr y =
      TrivSqZeroExt.inr (LinearMap.squareZeroFiberMul (0 : ℤ →ₗ[ℤ] ℤ) (x ⊗ₜ y)) := by
  simp [squareZeroFiberMul_tmul]

/-- The one-point simplicial set.
Catalogue: qt-def-extended-power. -/
def onePoint : SSet.{0} := (Functor.const _).obj PUnit

/-- `K^(1) ≅ K` levelwise (`Σ₁` is trivial).
Catalogue: qt-def-extended-power. -/
theorem extendedPower_one_bijective (K : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : K.obj m =>
      (Quot.mk _ (fun _ => x, fun _ => 1) : (SSet.extendedPower 1 K).obj m) := by
  refine ⟨fun x y h => ?_, ?_⟩
  · exact congrArg (Quot.lift (fun a => a.1 0) (fun a b ⟨σ, h₁, _⟩ => by
      rw [h₁, Function.comp_apply, Subsingleton.elim (σ.symm 0) 0])) h
  · rintro ⟨a⟩
    exact ⟨a.1 0, congrArg (Quot.mk (SSet.extendedPowerRel 1 K m))
      (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0])
        (funext fun j => Equiv.ext fun i => Subsingleton.elim _ _))⟩

/-- `pt^(2) = BΣ₂` has a single vertex (the `Σ₂`-quotient identifies the vertices of `EΣ₂`).
Catalogue: qt-def-extended-power. -/
theorem extendedPower_two_point_vertex :
    Subsingleton ((SSet.extendedPower 2 onePoint).obj (op ⦋0⦌)) := by
  have : Subsingleton (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1)) :=
    inferInstanceAs (Subsingleton (Fin 1))
  constructor
  rintro ⟨a⟩ ⟨b⟩
  let j₀ : Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1) := ⟨0, Nat.zero_lt_succ _⟩
  exact Quot.sound ⟨b.2 j₀ * (a.2 j₀)⁻¹, funext fun _ => rfl, funext fun j => by
    show b.2 j = b.2 j₀ * (a.2 j₀)⁻¹ * a.2 j
    rw [Subsingleton.elim j j₀, inv_mul_cancel_right]⟩

/-- The `Σ₂`-invariant `g ↦ (g₀⁻¹ g₁)(0)` of a 1-simplex `g` of `EΣ₂`.
Catalogue: qt-def-extended-power. -/
def permInvariant (g : Fin 2 → Equiv.Perm (Fin 2)) : Fin 2 := ((g 0)⁻¹ * g 1) 0

/-- `pt^(2) = BΣ₂` has distinct 1-simplices `(1, 1)` and `(1, (01))` (`EΣ₂` is not collapsed).
Catalogue: qt-def-extended-power. -/
theorem extendedPower_two_point_edges_ne (x : Fin 2 → onePoint.obj (op ⦋1⦌)) :
    (Quot.mk _ (x, ![1, 1]) : (SSet.extendedPower 2 onePoint).obj (op ⦋1⦌)) ≠
      Quot.mk _ (x, ![1, Equiv.swap 0 1]) := by
  intro h
  have h2 : permInvariant ![1, 1] = permInvariant ![1, Equiv.swap 0 1] :=
    congrArg (Quot.lift (fun a => permInvariant a.2) (fun a b ⟨σ, _, h₂⟩ => by
      rw [h₂]; simp only [permInvariant, mul_inv_rev, mul_assoc, inv_mul_cancel_left])) h
  exact absurd h2 (by decide)

/-- Probing with the `j`-th projection: `cr_{n⃗}` places `X_{e j}` in slot `j` through `ι`.
Catalogue: qt-con-multidegree-n-ary-cross-effect-of-a-multivariable-functor. -/
theorem multidegreeCrossEffect_probe {S : Type} {Cs : S → SSet.{0}} {C : SSet.{0}} {n : ℕ}
    {ns : S → ℕ} (e : Fin n ≃ Σ s, Fin (ns s)) (ι : ∀ s, Cs s ⟶ C) (j : Fin n) :
    SSet.multidegreeCrossEffect e ι (Pi.π _ j) =
      Pi.π (fun q : (Σ s, Fin (ns s)) => Cs q.1) (e j) ≫ ι (e j).1 := by
  simp [SSet.multidegreeCrossEffect]

/-- Degenerate case `S = pt`, `ι = 𝟙`, `e` canonical: `cr_{(n)}(F)` is `cr_n(F)` reindexed along
`C^n ≅ ∏_{(∗, i)} C`.
Catalogue: qt-con-multidegree-n-ary-cross-effect-of-a-multivariable-functor. -/
theorem multidegreeCrossEffect_unit {C D : SSet.{0}} {n : ℕ}
    (cr : (∏ᶜ fun _ : Fin n => C) ⟶ D) :
    Pi.lift (fun q : (Σ _ : PUnit.{1}, Fin n) => Pi.π (fun _ : Fin n => C) q.2) ≫
        SSet.multidegreeCrossEffect (Cs := fun _ => C) (Equiv.uniqueSigma fun _ => Fin n).symm
          (fun _ => 𝟙 C) cr = cr := by
  rw [SSet.multidegreeCrossEffect, ← Category.assoc]
  convert Category.id_comp cr
  ext j
  simp

/-- `B` for `n = 1`: the subsets of `{0, 1}` meeting `{0}` are `{0}` and `{0, 1}`.
Catalogue: qt-con-the-truncation-functors-u-i-and-the-index-sets-a-m-b. -/
theorem goodwillieIndexB_one : (SSet.goodwillieIndexB 1).card = 2 := by decide

/-- Degenerate: `B = ∅` for `n = 0` (`[n-1]` is empty).
Catalogue: qt-con-the-truncation-functors-u-i-and-the-index-sets-a-m-b. -/
theorem goodwillieIndexB_zero : SSet.goodwillieIndexB 0 = ∅ := by decide

/-- `A_2` for `n = 0`: three of the four pairs `(S₁, S₂)` of subsets of `{0}` contain `0` somewhere.
Catalogue: qt-con-the-truncation-functors-u-i-and-the-index-sets-a-m-b. -/
theorem goodwillieIndexA_two_zero : (SSet.goodwillieIndexA 2 0).card = 3 := by decide

/-- Degenerate: `A_0 = ∅` (the empty tuple has no entry containing `n`).
Catalogue: qt-con-the-truncation-functors-u-i-and-the-index-sets-a-m-b. -/
theorem goodwillieIndexA_zero : SSet.goodwillieIndexA 0 1 = ∅ := by decide

/-- `χ_m|N(I) × {F}` sends the vertex `T ∈ I` to `χ_m(T, F)`.
Catalogue: qt-con-the-truncation-functors-u-i-and-the-index-sets-a-m-b. -/
theorem truncationDiagram_app {m n : ℕ} {E : SSet.{0}}
    (χ : SSet.uliftFunctor.obj (nerve (Finset (Fin m × Fin (n + 1)))) ⊗ E ⟶ E)
    (I : Set (Finset (Fin m × Fin (n + 1)))) (F : E _⦋0⦌) (T : I) :
    (SSet.truncationDiagram χ I F).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm T)) =
      χ.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm T.1), F) := by
  change χ.app _ ((lift (SSet.uliftFunctor.map (nerveMap (Subtype.mono_coe (· ∈ I)).functor))
    (SSet.const F)).app _ _) = _
  congr 1
  refine Prod.ext ?_ ?_
  · exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · change E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op F = F
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]

/-- The identity is a truncation functor onto all objects (`τ≤∞`).
Catalogue: qt-con-postnikov-truncation-functor-2. -/
def idTruncation (X : SSet.{u}) : SSet.TruncationFunctor X fun _ => True where
  obj := 𝟙 X
  unit x := SSet.Edge.id x
  unit_natural {x x'} _ :=
    ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id
      (V := (SSet.truncation 2).obj X) x)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id
        (V := (SSet.truncation 2).obj X) x')).trans (Category.comp_id _)).symm
  mem _ := trivial
  universal x y _ := by
    have e (g : SSet.hoObj x ⟶ SSet.hoObj y) :
        SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id x).toTruncated ≫ g = g := by
      exact (congrArg (· ≫ g) (SSet.Truncated.HomotopyCategory.homMk_id
        (V := (SSet.truncation 2).obj X) x)).trans (Category.id_comp g)
    refine ⟨fun g g' h => ?_, fun g => ⟨g, ?_⟩⟩
    · exact (e g).symm.trans (h.trans (e g'))
    · exact e g
  transformation := ⟨fst X Δ[1], SSet.ι₀_fst X, SSet.ι₁_fst X, fun x =>
    (congrArg SSet.yonedaEquiv (lift_fst _ _)).trans
      (congrArg (fun α : ⦋1⦌ ⟶ ⦋0⦌ => X.map α.op x) (Subsingleton.elim _ _))⟩

/-- `τ≤∞ = id` is a truncation functor onto all objects.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem truncationFunctor_true (X : SSet.{u}) : Nonempty (SSet.TruncationFunctor X fun _ => True) :=
  ⟨idTruncation X⟩

/-- Non-instance: no truncation functor onto the empty class exists on a nonempty `X`.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem truncationFunctor_false (X : SSet.{u}) (x : X _⦋0⦌) :
    IsEmpty (SSet.TruncationFunctor X fun _ => False) :=
  ⟨fun L => L.mem x⟩

/-- Characterisation: `α_x` is the unique map with `α_x ∘ η_{θx} = θ(η_x)` in `hY`.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem comparison_unique {X Y : SSet.{u}} {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    (L : SSet.TruncationFunctor X P) (L' : SSet.TruncationFunctor Y Q) (θ : X ⟶ Y)
    (hθ : ∀ x, P x → Q (θ.app _ x)) (x : X _⦋0⦌)
    (α : SSet.hoObj (L'.obj.app _ (θ.app _ x)) ⟶ SSet.hoObj (θ.app _ (L.obj.app _ x)))
    (h : SSet.Truncated.HomotopyCategory.homMk (L'.unit (θ.app _ x)).toTruncated ≫ α =
      SSet.Truncated.HomotopyCategory.homMk ((L.unit x).map θ).toTruncated) :
    α = L.comparison L' θ hθ x :=
  (L'.universal _ _ (hθ _ (L.mem x))).1
    (h.trans ((L'.universal _ _ (hθ _ (L.mem x))).2 _).choose_spec.symm)

/-- `η` is invertible when `η^*` is onto `[b, a]` and one-to-one on `[b, b]`.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem isIso_of_precomp {C : Type*} [Category C] {a b : C} (η : a ⟶ b)
    (h₁ : Function.Surjective fun g : b ⟶ a => η ≫ g)
    (h₂ : Function.Injective fun g : b ⟶ b => η ≫ g) : IsIso η := by
  obtain ⟨r, hr⟩ := h₁ (𝟙 a)
  refine ⟨r, hr, h₂ ?_⟩
  change η ≫ r ≫ η = η ≫ 𝟙 b
  rw [← Category.assoc, show η ≫ r = 𝟙 a from hr, Category.id_comp, Category.comp_id]

/-- Onto all objects (`τ≤∞`) every unit `η_x` is an isomorphism in `hX`.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem unit_isIso {X : SSet.{u}} (L : SSet.TruncationFunctor X fun _ => True) (x : X _⦋0⦌) :
    IsIso (SSet.Truncated.HomotopyCategory.homMk (L.unit x).toTruncated) :=
  isIso_of_precomp _ (L.universal x x trivial).2 (L.universal x (L.obj.app _ x) trivial).1

/-- Non-instance: onto all objects, `L` acts on every edge `f` as `f` conjugated by the unit
isomorphisms, so a functor with units that are not natural (one killing every edge of `BG`, with
identity units) is not a truncation functor.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem truncationFunctor_true_map {X : SSet.{u}} (L : SSet.TruncationFunctor X fun _ => True)
    {x x' : X _⦋0⦌} (f : SSet.Edge x x') :
    haveI := unit_isIso L x
    SSet.Truncated.HomotopyCategory.homMk (f.map L.obj).toTruncated =
      inv (SSet.Truncated.HomotopyCategory.homMk (L.unit x).toTruncated) ≫
        SSet.Truncated.HomotopyCategory.homMk f.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk (L.unit x').toTruncated := by
  rw [IsIso.eq_inv_comp, L.unit_natural]

/-- The unit is invertible in `hX` at every object with `P`.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem unit_isIso_of_mem {X : SSet.{u}} {P : X _⦋0⦌ → Prop} (L : SSet.TruncationFunctor X P)
    {x : X _⦋0⦌} (hx : P x) :
    IsIso (SSet.Truncated.HomotopyCategory.homMk (L.unit x).toTruncated) :=
  isIso_of_precomp _ (L.universal x x hx).2 (L.universal x (L.obj.app _ x) (L.mem x)).1

open InfinityCat in
/-- A truncation functor of a quasi-category is left adjoint to the inclusion of the full
subcategory on the objects with `P`, and the edges `unit x` are the components of the unit of the
adjunction.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem truncationFunctor_exists_adjunction {X : SSet.QCat.{u}} {P : Set (X.obj _⦋0⦌)}
    (L : SSet.TruncationFunctor X.obj fun x => x ∈ P) :
    ∃ (F : X ⟶ fullQCat X P) (adj : Adjunction F (fullQCatι X P)),
      F.hom ≫ (fullQCatι X P).hom = L.obj ∧
        ∀ x, SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ adj.unit) = (L.unit x).edge := by
  have := X.property
  obtain ⟨η, h₀, h₁, hη⟩ := L.transformation
  have hL : IsInvertibleTransformation (η ≫ L.obj) := fun x => by
    have key := (L.universal x _ (L.mem (L.obj.app _ x))).1 (L.unit_natural (L.unit x))
    have := unit_isIso_of_mem L (L.mem x)
    rw [← key] at this
    exact isInvertibleEdge_of_edge_eq (f := (L.unit x).map L.obj)
      (congrArg (L.obj.app _) (hη x).symm) ((CoreKan.isInvertibleEdge_iff_isIso _).2 this)
  obtain ⟨F, adj, hF, hu, -⟩ := exists_adjunction_fullSubcomplex_of_idempotent L.obj η h₀ h₁ L.mem
    (fun x hx => isInvertibleEdge_of_edge_eq (hη x).symm
      ((CoreKan.isInvertibleEdge_iff_isIso _).2 (unit_isIso_of_mem L hx))) hL
  exact ⟨F, adj, hF, fun x => by rw [hu]; exact hη x⟩

open InfinityCat in
/-- A left adjoint to the inclusion of the full subcategory on the objects with `P` is a
truncation functor.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
def truncationFunctorOfAdjunction {X : SSet.QCat.{u}} {P : Set (X.obj _⦋0⦌)} {F : X ⟶ fullQCat X P}
    (adj : Adjunction F (fullQCatι X P)) : SSet.TruncationFunctor X.obj fun x => x ∈ P where
  obj := F.hom ≫ (fullQCatι X P).hom
  unit x := TwoCells.componentEdge (f := 𝟙 X) (g := F ≫ fullQCatι X P) adj.unit adj.ι₀_unit
    adj.ι₁_unit x
  unit_natural f := (HoCat.component_natural (f := 𝟙 X) (g := F ≫ fullQCatι X P) adj.unit
    adj.ι₀_unit adj.ι₁_unit f).symm
  mem x := (vertex_mem_fullSubcomplex_iff _).1 (F.hom.app _ x).2
  universal x y hy := by
    let y' : (fullQCat X P).obj _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
    obtain ⟨h⟩ := fullyFaithful_functor_fullQCatι (C := X) (P := P)
    have hG : Function.Bijective fun m : (HoCat.functor F).obj
        (SSet.Truncated.HomotopyCategory.mk x) ⟶ SSet.Truncated.HomotopyCategory.mk y' =>
        (HoCat.functor (fullQCatι X P)).map m := h.map_bijective _ _
    refine (Function.Bijective.of_comp_iff (fun g : SSet.hoObj _ ⟶ SSet.hoObj y => _ ≫ g) hG).1 ?_
    refine (congrArg Function.Bijective (funext fun m => ?_)).mp
      (adj.homotopyCategoryAdjunction.homEquiv (SSet.Truncated.HomotopyCategory.mk x)
        (SSet.Truncated.HomotopyCategory.mk y')).bijective
    exact adj.homotopyCategoryAdjunction.homEquiv_unit _ _ m
  transformation := ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, fun _ => rfl⟩

open InfinityCat in
/-- A quasi-category has a truncation functor onto its objects with `P` exactly when the inclusion
of the full subcategory on these objects has a left adjoint.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem nonempty_truncationFunctor_iff {X : SSet.QCat.{u}} {P : Set (X.obj _⦋0⦌)} :
    Nonempty (SSet.TruncationFunctor X.obj fun x => x ∈ P) ↔
      ∃ F : X ⟶ fullQCat X P, Nonempty (Adjunction F (fullQCatι X P)) :=
  ⟨fun ⟨L⟩ => let ⟨F, adj, _⟩ := truncationFunctor_exists_adjunction L; ⟨F, ⟨adj⟩⟩,
    fun ⟨_, ⟨adj⟩⟩ => ⟨truncationFunctorOfAdjunction adj⟩⟩

open CommMonSanity in
/-- Non-instance: a truncation functor of `K(ℤ/2, 2)` onto all objects is not constant, although
the homotopy category of `K(ℤ/2, 2)` is the point.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
theorem truncationFunctor_obj_ne_zeroHom
    (L : SSet.TruncationFunctor eilenbergMacLaneTwo fun _ => True) :
    L.obj ≠ eilenbergMacLaneTwo.zeroHom _ := by
  intro hL
  obtain ⟨η, h₀, h₁, -⟩ := L.transformation
  have e : eilenbergMacLaneTwo.w ((SSet.ι₀ ≫ η).app (op ⦋2⦌) eilenbergMacLaneTwo.s) =
      eilenbergMacLaneTwo.w ((SSet.ι₁ ≫ η).app (op ⦋2⦌) eilenbergMacLaneTwo.s) :=
    eilenbergMacLaneTwo.val_const_eq (SSet.yonedaEquiv (curry η))
  rw [h₀, h₁, hL] at e
  exact absurd (eilenbergMacLaneTwo.w_s.symm.trans e) (by decide)

end QuasicategoryOperadUnitSanity

namespace QuasicategoryOperadUnitSanity

namespace Prep

attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- A monoid `M` as a monoid object of `(Type u, ×)`. -/
abbrev monObjOfMonoid (M : Type u) [Monoid M] : MonObj M where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by cat_disch
  mul_one := by cat_disch
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; simp [_root_.mul_assoc]

section NervePlumbing

variable {C : Type u} [SmallCategory C]

/-- The comparison `h(N C) ⥤ C` (the counit of `h ⊣ N`) is fully faithful. -/
def nerveHoFullyFaithful :
    (SSet.Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((SSet.truncation 2).obj (nerve C)))).FullyFaithful :=
  (Cat.equivOfIso (asIso (SSet.Truncated.nerve₂Adj.counit.app (Cat.of C)))).fullyFaithfulFunctor

/-- The comparison `h(N C) ⥤ C` sends the class of the edge of `f` back to `f`. -/
theorem nerve_homEquiv_map_id (x y : (nerve C) _⦋0⦌) (f : nerveEquiv x ⟶ nerveEquiv y) :
    nerve.homEquiv ((nerve.homEquiv.symm f).toTruncated.map
      (𝟙 ((SSet.truncation 2).obj (nerve C)))) = f := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g, rfl⟩ := (nerve.homEquiv (x := nerveEquiv.symm x) (y := nerveEquiv.symm y)).surjective f
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
  rw [Equiv.symm_apply_apply]
  exact (nerve.homEquiv_edgeMk g).trans (nerve.homEquiv_edgeMk g).symm

/-- The comparison `h(N C) ⥤ C` sends the class of an edge `e` to `nerve.homEquiv e`. -/
theorem nerveHo_map_homMk {x y : (nerve C) _⦋0⦌} (e : SSet.Edge x y) :
    (SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj (nerve C)))).map
      (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e := by
  obtain ⟨g, rfl⟩ := nerve.homEquiv.symm.surjective e
  exact (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
    ((nerve_homEquiv_map_id x y g).trans (nerve.homEquiv.apply_symm_apply g).symm)

/-- The comparison `h(N C) ⥤ C` sends the class of the edge of `g` back to `g`. -/
theorem nerveHo_map_homMk_symm {x y : (nerve C) _⦋0⦌} (g : nerveEquiv x ⟶ nerveEquiv y) :
    (SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj (nerve C)))).map
      (SSet.Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm g).toTruncated) = g :=
  (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
    (nerve_homEquiv_map_id x y g)

/-- `nerve.homEquiv` carries the image of an edge under `N F` to `F` of its morphism. -/
theorem homEquiv_map_nerveMap (F : C ⥤ C) {x y : (nerve C) _⦋0⦌} (e : SSet.Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap g F

end NervePlumbing

/-- `τ≤-1` on `Set` (made small), the support `α ↦ PLift (Nonempty α)`. -/
def setSupport : AsSmall.{1} Type ⥤ AsSmall.{1} Type :=
  AsSmall.down ⋙
    (show Type ⥤ Type from
      { obj := fun α => PLift (Nonempty α)
        map := fun f => ↾fun p => ⟨p.down.map f⟩ }) ⋙ AsSmall.up

/-- The unit `η_α : α → τ≤-1 α`, `a ↦ ⟨a⟩`. -/
def setSupportUnit : 𝟭 (AsSmall.{1} Type) ⟶ setSupport where
  app c := AsSmall.up.map (↾fun a => ⟨⟨a⟩⟩)
  naturality _ _ _ := ULift.ext _ _ (by ext; rfl)

/-- `η_α^* : [τ≤-1 α, β] → [α, β]` is bijective for every subsingleton `β`. -/
theorem setSupportUnit_bijective (c y : AsSmall.{1} Type)
    (hy : Subsingleton (AsSmall.down.obj y)) :
    Function.Bijective fun g : setSupport.obj c ⟶ y => setSupportUnit.app c ≫ g := by
  refine ⟨fun g g' _ => ULift.ext _ _ (by ext; exact hy.elim _ _),
    fun h => ⟨AsSmall.up.map (↾fun p => AsSmall.down.map h (Classical.choice p.down)), ?_⟩⟩
  exact ULift.ext _ _ (by ext; exact hy.elim _ _)

end Prep

namespace Prep

/-- The inclusion of the centre `Z(A) ⊆ A` of a monoid in `(Type u, ×)` exhibits the
centre: it is a central monoid map through which every central monoid map factors uniquely.
Catalogue: qt-con-center-of-an-ek-algebra. -/
theorem isCenter_center (A : Type u) [Monoid A] :
    @MonObj.IsCenter (Type u) _ _ _ (Submonoid.center A) A (monObjOfMonoid _) (monObjOfMonoid A)
      (↾(Subtype.val : Submonoid.center A → A)) := by
  let := monObjOfMonoid A
  let := monObjOfMonoid (Submonoid.center A)
  refine ⟨⟨by ext; rfl, by ext; rfl⟩, ?_, fun W _ φ hφ hc => ?_⟩
  · ext ⟨z, a⟩
    exact (Submonoid.mem_center_iff.1 z.2 a).symm
  · have hcomm (w : W) (g : A) : g * φ w = φ w * g :=
      (ConcreteCategory.congr_hom (CC := fun X ↦ X) hc (w, g)).symm
    refine ⟨↾fun w => ⟨φ w, Submonoid.mem_center_iff.2 (hcomm w)⟩, ⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
    · ext u
      exact ConcreteCategory.congr_hom (CC := fun X ↦ X) hφ.one_hom u
    · ext p
      exact ConcreteCategory.congr_hom (CC := fun X ↦ X) hφ.mul_hom p
    · rintro ψ ⟨-, h⟩
      ext w
      exact ConcreteCategory.congr_hom (CC := fun X ↦ X) h w

section Nerve

variable {C : Type u} [SmallCategory C]

/-- A reflection `η : 𝟭 ⟶ L` of `C` onto `P` is a truncation functor on `N C` onto `P`.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
def truncationFunctorOfReflection (L : C ⥤ C) (η : 𝟭 C ⟶ L) (P : C → Prop)
    (hmem : ∀ c, P (L.obj c))
    (huniv : ∀ c y, P y → Function.Bijective fun g : L.obj c ⟶ y => η.app c ≫ g) :
    SSet.TruncationFunctor (nerve C) fun x => P (nerveEquiv x) where
  obj := nerveMap L
  unit x := nerve.homEquiv.symm (η.app (nerveEquiv x))
  unit_natural {x x'} f := by
    apply (nerveHoFullyFaithful (C := C)).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    erw [nerveHo_map_homMk_symm, nerveHo_map_homMk_symm]
    rw [nerveHo_map_homMk, nerveHo_map_homMk, homEquiv_map_nerveMap]
    exact (η.naturality (nerve.homEquiv f)).symm
  mem x := hmem (nerveEquiv x)
  universal x y hy := by
    let e₁ := (nerveHoFullyFaithful (C := C)).homEquiv (X := SSet.hoObj ((nerveMap L).app _ x))
      (Y := SSet.hoObj y)
    let e₂ := (nerveHoFullyFaithful (C := C)).homEquiv (X := SSet.hoObj x) (Y := SSet.hoObj y)
    have key : (fun g : SSet.hoObj ((nerveMap L).app _ x) ⟶ SSet.hoObj y =>
        SSet.Truncated.HomotopyCategory.homMk
          (nerve.homEquiv.symm (η.app (nerveEquiv x))).toTruncated ≫ g) =
        e₂.symm ∘ (fun g : L.obj (nerveEquiv x) ⟶ nerveEquiv y => η.app (nerveEquiv x) ≫ g) ∘
          e₁ := by
      funext g
      apply e₂.injective
      refine ((SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve C)))).map_comp _ _).trans ?_
      refine Eq.trans ?_ (e₂.apply_symm_apply _).symm
      exact congrArg (fun f : nerveEquiv x ⟶ L.obj (nerveEquiv x) => f ≫ e₁ g)
        ((SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
          (nerve_homEquiv_map_id _ ((nerveMap L).app _ x) (η.app (nerveEquiv x))))
    rw [key]
    exact e₂.symm.bijective.comp ((huniv _ _ hy).comp e₁.bijective)

end Nerve

end Prep

/-- The centre of the noncommutative matrix monoid `M₂(ℤ)` (the scalar matrices), with its
inclusion, exhibits the centre of `M₂(ℤ)` as a monoid object of `(Type, ×)` (`k = 1`); a proper
centre, since `M₂(ℤ)` is not commutative.
Catalogue: qt-con-center-of-an-ek-algebra. -/
theorem matrix_isCenter_prepWitness :
    @MonObj.IsCenter Type _ _ _ (Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ))
      (Matrix (Fin 2) (Fin 2) ℤ) (Prep.monObjOfMonoid _) (Prep.monObjOfMonoid _)
      (↾Subtype.val) :=
  Prep.isCenter_center _

/-- The Postnikov truncation `τ≤-1` of the ∞-category `N(Set)`: the support
`α ↦ PLift (Nonempty α)` with unit `a ↦ ⟨a⟩`, onto the (`-1`)-truncated objects, the
subsingletons; not the identity, since `Bool ↦ PLift (Nonempty Bool)` collapses two points.
Catalogue: qt-con-postnikov-truncation-functor-2. -/
def setTrunc_prepWitness :
    SSet.TruncationFunctor (nerve (AsSmall.{1} Type))
      fun x => Subsingleton (AsSmall.down.obj (nerveEquiv x)) :=
  Prep.truncationFunctorOfReflection Prep.setSupport Prep.setSupportUnit
    (fun c => Subsingleton (AsSmall.down.obj c))
    (fun _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩) Prep.setSupportUnit_bijective

open Topology in
/-- Agreement: `SSet.IsTruncatedObject k X z` is HA p. 1217's notion: every mapping space
`Map_X(d, z)` is a `k`-truncated Kan complex, i.e. its homotopy groups vanish above `k` at every
vertex (and it is nonempty when `k ≤ -2`).
Catalogue: qt-def-n-truncated-object. -/
theorem isTruncatedObject_agreement (k : ℤ) (X : SSet.{u}) (z : X _⦋0⦌) :
    SSet.IsTruncatedObject k X z ↔ ∀ d : X _⦋0⦌,
      (k ≤ -2 → Nonempty ((SSet.homSpace X d z) _⦋0⦌)) ∧
        ∀ (v : (SSet.homSpace X d z) _⦋0⦌) (i : ℕ), k < i →
          Subsingleton (π_ i |SSet.homSpace X d z| (SSet.vertexPoint v)) :=
  Iff.rfl

/-- Agreement: `u : 1 → A` is a quasi-unit (HA Remark 5.4.4.3, Definition 5.4.3.1) iff it is both
a left unit, `μ ∘ (u ⊗ id) ∘ λ⁻¹ = id`, and a right unit, `μ ∘ (id ⊗ u) ∘ ρ⁻¹ = id`.
Catalogue: qt-def-quasi-unit. -/
theorem isQuasiUnit_agreement {D : Type*} [Category D] [MonoidalCategory D]
    (A : NonUnitalMon D) (u : 𝟙_ D ⟶ A.X) :
    CategoryTheory.NonUnitalMon.IsQuasiUnit A u ↔
      (λ_ A.X).inv ≫ u ▷ A.X ≫ A.mul = 𝟙 A.X ∧ (ρ_ A.X).inv ≫ A.X ◁ u ≫ A.mul = 𝟙 A.X :=
  Iff.rfl

/-- Agreement: `f : A → B` is quasi-unital (HA Remark 5.4.4.3) iff `A` admits a quasi-unit `u`
with `f ∘ u` a quasi-unit for `B`.
Catalogue: qt-def-quasi-unit. -/
theorem hom_isQuasiUnital_agreement {D : Type*} [Category D] [MonoidalCategory D]
    {A B : NonUnitalMon D} (f : NonUnitalMon.Hom A B) :
    CategoryTheory.NonUnitalMon.Hom.IsQuasiUnital f ↔
      ∃ u : 𝟙_ D ⟶ A.X,
        CategoryTheory.NonUnitalMon.IsQuasiUnit A u ∧
          CategoryTheory.NonUnitalMon.IsQuasiUnit B (u ≫ f.hom) :=
  Iff.rfl

/-- Agreement: a `NonUnitalRing` structure on an abelian group `(A, +)` is exactly a bilinear,
associative multiplication `m : A × A → A` (HA §5.4.3, p. 933).
Catalogue: qt-def-rng-nonunital-ring. -/
theorem nonUnitalRing_agreement {A : Type*} [G : AddCommGroup A] (m : A → A → A) :
    (∃ R : NonUnitalRing A, R.toAddCommGroup = G ∧ ∀ a b, R.mul a b = m a b) ↔
      (∀ a b c, m a (b + c) = m a b + m a c) ∧ (∀ a b c, m (a + b) c = m a c + m b c) ∧
        ∀ a b c, m (m a b) c = m a (m b c) := by
  constructor
  · rintro ⟨R, rfl, hm⟩
    obtain rfl : m = fun a b => R.mul a b := funext fun a => funext fun b => (hm a b).symm
    let := R
    exact ⟨fun a b c => mul_add a b c, fun a b c => add_mul a b c, fun a b c => mul_assoc a b c⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have z₁ (a : A) : m 0 a = 0 := by
      have h := h₂ 0 0 a
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have z₂ (a : A) : m a 0 = 0 := by
      have h := h₁ a 0 0
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    let R : NonUnitalRing A :=
      { G with
        mul := m
        left_distrib := h₁
        right_distrib := h₂
        zero_mul := z₁
        mul_zero := z₂
        mul_assoc := h₃ }
    exact ⟨R, rfl, fun _ _ => rfl⟩

end QuasicategoryOperadUnitSanity

