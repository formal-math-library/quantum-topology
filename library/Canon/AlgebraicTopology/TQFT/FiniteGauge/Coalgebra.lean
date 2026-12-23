import Canon.AlgebraicTopology.TQFT.FiniteGauge.CentralExtension
import Canon.RingTheory.Coalgebra.Comodule
import Canon.Skein.Surface.Pants
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.SimpleModule.Basic


open CategoryTheory Coalgebra
open scoped TensorProduct

universe u v w

noncomputable section

namespace CategoryTheory.Groupoid.MultiplicativeLineBundle

variable {N : Type u} [Groupoid.{v} N] (K : MultiplicativeLineBundle.{u, v, w} N)

abbrev Sections : Type _ := ∀ f : Σ X Y : N, X ⟶ Y, K.line f.2.2

def comul {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) : K.Sections →ₗ[ℂ] K.line f ⊗[ℂ] K.line g :=
  (K.mul rfl).symm.toLinearMap ∘ₗ LinearMap.proj (⟨X, Z, f ≫ g⟩ : Σ X Y : N, X ⟶ Y)

def comulTotal [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
    [∀ X Y : N, DecidableEq (X ⟶ Y)] :
    K.Sections →ₗ[ℂ] K.Sections ⊗[ℂ] K.Sections :=
  ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z),
    TensorProduct.map
      (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.1⟩)
      (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.2⟩) ∘ₗ
      K.comul p.2.2.2.1 p.2.2.2.2

def counit [Fintype N] : K.Sections →ₗ[ℂ] ℂ :=
  ∑ X : N, innerₛₗ ℂ (K.unit X) ∘ₗ LinearMap.proj (⟨X, X, 𝟙 X⟩ : Σ X Y : N, X ⟶ Y)

abbrev L2Sections : Type _ := PiLp 2 fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2

def lineConj {X Y : N} (f : X ⟶ Y) : K.line (Groupoid.inv f) →ₗ⋆[ℂ] K.line f :=
  haveI : FiniteDimensional ℂ (K.line f) :=
    Module.finite_of_finrank_eq_succ (K.line f).finrank_eq_one
  haveI : CompleteSpace (K.line f) := FiniteDimensional.complete ℂ _
  (InnerProductSpace.toDual ℂ (K.line f)).symm.toLinearEquiv.toLinearMap ∘ₛₗ
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ((TensorProduct.mk ℂ (K.line f)
      (K.line (Groupoid.inv f))).compr₂ (innerₛₗ ℂ (K.unit X) ∘ₗ
        (K.mul (Groupoid.comp_inv f)).toLinearMap)).flip)

def conj : K.Sections →ₗ⋆[ℂ] K.Sections where
  toFun a f := K.lineConj f.2.2 (a ⟨f.2.1, f.1, Groupoid.inv f.2.2⟩)
  map_add' _ _ := funext fun f => map_add (K.lineConj f.2.2) _ _
  map_smul' c _ := funext fun f => LinearMap.map_smulₛₗ (K.lineConj f.2.2) c _

abbrev DualSections : Type _ := ∀ f : Σ X Y : N, X ⟶ Y, Module.Dual ℂ (K.line f.2.2)

def dualMul [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
    [∀ X Y : N, DecidableEq (X ⟶ Y)] :
    K.DualSections →ₗ[ℂ] K.DualSections →ₗ[ℂ] K.DualSections :=
  ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z),
    ((TensorProduct.mapBilinear (RingHom.id ℂ) (K.line p.2.2.2.1) (K.line p.2.2.2.2) ℂ ℂ).compl₁₂
      (LinearMap.proj (⟨_, _, p.2.2.2.1⟩ : Σ X Y : N, X ⟶ Y))
      (LinearMap.proj (⟨_, _, p.2.2.2.2⟩ : Σ X Y : N, X ⟶ Y))).compr₂
      (LinearMap.single ℂ (fun h : Σ X Y : N, X ⟶ Y => Module.Dual ℂ (K.line h.2.2))
          ⟨_, _, p.2.2.2.1 ≫ p.2.2.2.2⟩ ∘ₗ
        LinearMap.lcomp ℂ ℂ (K.mul rfl).symm.toLinearMap ∘ₗ
          LinearMap.llcomp ℂ _ (ℂ ⊗[ℂ] ℂ) ℂ (TensorProduct.lid ℂ ℂ).toLinearMap)

def dualOne [Fintype N] [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)] : K.DualSections :=
  ∑ X : N, Pi.single (⟨X, X, 𝟙 X⟩ : Σ X Y : N, X ⟶ Y) (innerₛₗ ℂ (K.unit X))

















end CategoryTheory.Groupoid.MultiplicativeLineBundle

namespace DijkgraafWitten

variable (Γ : Type u) [Group Γ]




instance instFintypeConjGroupoid [Fintype Γ] : Fintype (ConjGroupoid Γ) :=
  inferInstanceAs (Fintype (Σ _ : SingleObj (ConjAct Γ), Γ))

instance instDecidableEqConjGroupoid [DecidableEq Γ] : DecidableEq (ConjGroupoid Γ) :=
  inferInstanceAs (DecidableEq (Σ _ : SingleObj (ConjAct Γ), Γ))

instance instFintypeHomConjGroupoid [Fintype Γ] [DecidableEq Γ] (X Y : ConjGroupoid Γ) :
    Fintype (@Quiver.Hom (ConjGroupoid Γ)
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toQuiver X Y) :=
  inferInstanceAs (Fintype {m : ConjAct Γ // m • X.back = Y.back})

instance instDecidableEqHomConjGroupoid [DecidableEq Γ] (X Y : ConjGroupoid Γ) :
    DecidableEq (@Quiver.Hom (ConjGroupoid Γ)
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toQuiver X Y) :=
  haveI : DecidableEq (ConjAct Γ) := inferInstanceAs (DecidableEq Γ)
  inferInstanceAs (DecidableEq {m : ConjAct Γ // m • X.back = Y.back})

def untwistedMul [Fintype Γ] : (Γ × Γ → ℂ) ⊗[ℂ] (Γ × Γ → ℂ) →ₗ[ℂ] (Γ × Γ → ℂ) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b p => ∑ x, a (x, p.2) * b (x⁻¹ * p.1, p.2))
    (fun a a' b => by ext p; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c a b => by ext p; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun a b b' => by ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c a b => by
      ext p; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])

def untwistedOne [DecidableEq Γ] : Γ × Γ → ℂ := fun p => if p.1 = 1 then 1 else 0

def untwistedComul [Fintype Γ] [DecidableEq Γ] :
    (Γ × Γ → ℂ) →ₗ[ℂ] (Γ × Γ → ℂ) ⊗[ℂ] (Γ × Γ → ℂ) :=
  (TensorProduct.piScalarRight ℂ ℂ (Γ × Γ → ℂ) (Γ × Γ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun q => LinearMap.pi fun p =>
      (PrincipalBundle.holonomyPairComp Γ p q).elim 0 fun r => LinearMap.proj r

def untwistedCounit [Fintype Γ] : (Γ × Γ → ℂ) →ₗ[ℂ] ℂ :=
  ∑ x : Γ, LinearMap.proj (x, 1)

variable [TopologicalSpace Γ]

def pantsStateEquiv [DiscreteTopology Γ] [Fintype Γ] [DecidableEq Γ] {Y : Type v}
    [TopologicalSpace Y]
    (φ : Fin 3 → C(AddCircle (1 : ℝ), Y))
    (e : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) ≃
      (Γ × Γ) × (Γ × Γ)) :
    (Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) → ℂ) ≃ₗ[ℂ]
      (Γ × Γ → ℂ) ⊗[ℂ] (Γ × Γ → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ ((Equiv.prodComm _ _).trans e.symm) ≪≫ₗ
    LinearEquiv.curry (R := ℂ) (M := ℂ) (V := Γ × Γ) (V₂ := Γ × Γ) ≪≫ₗ
    (TensorProduct.piScalarRight (R := ℂ) (S := ℂ) (N := Γ × Γ → ℂ) (ι := Γ × Γ)).symm

def pantsBoundary (k : Fin 3) : C(AddCircle (1 : ℝ), standardPants) where
  toFun t := ⟨standardPantsBoundary k (AddCircle.toCircle t), by
    set θ := AddCircle.toCircle t
    have hθ : ‖(θ : ℂ)‖ = 1 := Circle.norm_coe θ
    have h4 : ‖(θ : ℂ) / 4‖ = 1 / 4 := by rw [norm_div, hθ]; norm_num
    have hI : ‖Complex.I * θ‖ = 1 := by rw [norm_mul, Complex.norm_I, hθ, one_mul]
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have hmem : ∀ w : ℂ, w ∈ standardPants ↔ ‖w‖ ≤ 1 ∧ 1 / 4 ≤ ‖w + 1 / 2‖ ∧
        1 / 4 ≤ ‖w - 1 / 2‖ := fun w => by
      simp only [standardPants, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        Set.mem_union, not_or, not_lt, dist_eq_norm, sub_zero, sub_neg_eq_add]
    fin_cases k
    · change 1 / 2 - (θ : ℂ) / 4 ∈ standardPants
      rw [hmem]
      refine ⟨(norm_sub_le _ _).trans (by rw [hh, h4]; norm_num), ?_, ?_⟩
      · rw [show 1 / 2 - (θ : ℂ) / 4 + 1 / 2 = 1 - (θ : ℂ) / 4 by ring]
        have := norm_sub_norm_le (1 : ℂ) ((θ : ℂ) / 4); rw [h1, h4] at this; linarith
      · rw [show 1 / 2 - (θ : ℂ) / 4 - 1 / 2 = -((θ : ℂ) / 4) by ring, norm_neg, h4]
    · change -(1 / 2) + (θ : ℂ) / 4 ∈ standardPants
      rw [hmem]
      refine ⟨(norm_add_le _ _).trans (by rw [norm_neg, hh, h4]; norm_num), ?_, ?_⟩
      · rw [show -(1 / 2) + (θ : ℂ) / 4 + 1 / 2 = (θ : ℂ) / 4 by ring, h4]
      · rw [show -(1 / 2) + (θ : ℂ) / 4 - 1 / 2 = -(1 - (θ : ℂ) / 4) by ring, norm_neg]
        have := norm_sub_norm_le (1 : ℂ) ((θ : ℂ) / 4); rw [h1, h4] at this; linarith
    · change Complex.I * θ ∈ standardPants
      rw [hmem]
      refine ⟨hI.le, ?_, ?_⟩
      · have := norm_sub_norm_le (Complex.I * θ) (-(1 / 2))
        rw [hI, norm_neg, hh, sub_neg_eq_add] at this; linarith
      · have := norm_sub_norm_le (Complex.I * θ) (1 / 2); rw [hI, hh] at this; linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc := (continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := (1 : ℝ))))
    fin_cases k <;> simp only [standardPantsBoundary] <;> fun_prop

def pantsPath (k : Fin 2) : C(unitInterval, standardPants) where
  toFun t := ⟨((![1, -1] k * (1 - (t : ℝ)) / 4 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I, by
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hs : (![1, -1] k : ℝ) = 1 ∨ (![1, -1] k : ℝ) = -1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    set s : ℝ := ![1, -1] k
    set τ : ℝ := (t : ℝ)
    have hmem : ∀ w : ℂ, w ∈ standardPants ↔ ‖w‖ ≤ 1 ∧ 1 / 4 ≤ ‖w + 1 / 2‖ ∧
        1 / 4 ≤ ‖w - 1 / 2‖ := fun w => by
      simp only [standardPants, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        Set.mem_union, not_or, not_lt, dist_eq_norm, sub_zero, sub_neg_eq_add]
    have hre : ∀ c : ℝ, |s * (1 - τ) / 4 + c| ≤
        ‖((s * (1 - τ) / 4 : ℝ) : ℂ) + (τ : ℂ) * Complex.I + (c : ℂ)‖ := fun c => by
      refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hmem]
    refine ⟨?_, ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0]
      rcases hs with h | h <;> rw [h] <;>
        [rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonpos (by linarith)]] <;> linarith
    · refine le_trans ?_ ((hre (1 / 2)).trans_eq (by congr 1; push_cast; ring))
      rcases hs with h | h <;> rw [h] <;>
        [rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> linarith
    · refine le_trans ?_ ((hre (-(1 / 2))).trans_eq (by congr 1; push_cast; ring))
      rcases hs with h | h <;> rw [h] <;>
        [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonpos (by linarith)]] <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

variable {Γ} in
def HasPantsHolonomy [DiscreteTopology Γ]
    (T : PrincipalBundle.BoundaryBasedBundle Γ pantsBoundary) (p : (Γ × Γ) × (Γ × Γ)) : Prop :=
  ((∃ γ : C(unitInterval, T.bundle.E), γ 0 = T.point 0 ∧
      (∀ t : unitInterval, T.bundle.proj (γ t) = pantsBoundary 0 ((t : ℝ) : AddCircle (1 : ℝ))) ∧
      γ 1 = MulOpposite.op p.1.1 • T.point 0) ∧
    ∃ γ : C(unitInterval, T.bundle.E), γ 0 = T.point 1 ∧
      (∀ t : unitInterval, T.bundle.proj (γ t) = pantsBoundary 1 ((t : ℝ) : AddCircle (1 : ℝ))) ∧
      γ 1 = MulOpposite.op p.2.1 • T.point 1) ∧
  ((∃ δ : C(unitInterval, T.bundle.E), δ 0 = T.point 0 ∧
      (∀ t : unitInterval, T.bundle.proj (δ t) = pantsPath 0 t) ∧
      δ 1 = MulOpposite.op p.1.2 • T.point 2) ∧
    ∃ δ : C(unitInterval, T.bundle.E), δ 0 = T.point 1 ∧
      (∀ t : unitInterval, T.bundle.proj (δ t) = pantsPath 1 t) ∧
      δ 1 = MulOpposite.op p.2.2 • T.point 2)

variable {Γ} in
def IsPantsHolonomyMap [DiscreteTopology Γ]
    (f : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ pantsBoundary)) →
      (Γ × Γ) × (Γ × Γ)) : Prop :=
  ∀ T p, HasPantsHolonomy T p → f (Quotient.mk _ T) = p

def pantsHolonomyStateEquiv [DiscreteTopology Γ] [Fintype Γ] [DecidableEq Γ]
    (e : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ pantsBoundary)) ≃
      (Γ × Γ) × (Γ × Γ)) (_he : IsPantsHolonomyMap e) :
    (Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ pantsBoundary)) → ℂ) ≃ₗ[ℂ]
      (Γ × Γ → ℂ) ⊗[ℂ] (Γ × Γ → ℂ) :=
  pantsStateEquiv Γ pantsBoundary e

end DijkgraafWitten

namespace Coalgebra

structure Antiinvolution (A : Type*) [AddCommMonoid A] [Module ℂ A] [Coalgebra ℂ A] where
  bar : A →ₗ⋆[ℂ] A
  bar_bar : ∀ a, bar (bar a) = a
  comul_bar : ∀ (a : A) (n : ℕ) (x y : Fin n → A), comul (R := ℂ) a = ∑ i, x i ⊗ₜ[ℂ] y i →
    comul (R := ℂ) (bar a) = ∑ i, bar (y i) ⊗ₜ[ℂ] bar (x i)

structure UnitaryStructure (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [Coalgebra ℂ A] extends Antiinvolution A where
  inner_comul_left : ∀ a b c : A,
    inner ℂ (comul (R := ℂ) a) (b ⊗ₜ[ℂ] c) = inner ℂ (a ⊗ₜ[ℂ] bar c) (comul (R := ℂ) b)
  inner_comul_right : ∀ a b c : A,
    inner ℂ (comul (R := ℂ) a) (b ⊗ₜ[ℂ] c) = inner ℂ (bar b ⊗ₜ[ℂ] a) (comul (R := ℂ) c)

end Coalgebra

def RightComodule.IsUnitary {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [Coalgebra ℂ A] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Coalgebra.UnitaryStructure A) (P : RightComodule ℂ A E) : Prop :=
  ∀ (x y : E) (a : A), inner ℂ (P.coact x) (y ⊗ₜ[ℂ] a) = inner ℂ (x ⊗ₜ[ℂ] U.bar a) (P.coact y)

def RightComodule.dualCoact {R C M : Type*} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (P : RightComodule R C M) : Module.Dual R M →ₗ[R] C ⊗[R] Module.Dual R M :=
  ∑ i, (TensorProduct.mk R C (Module.Dual R M)).flip ((Module.Free.chooseBasis R M).coord i) ∘ₗ
    (TensorProduct.lid R C).toLinearMap ∘ₗ
      LinearMap.applyₗ (P.coact (Module.Free.chooseBasis R M i)) ∘ₗ LinearMap.rTensorHom C

def RightComodule.dual {R C M : Type*} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (P : RightComodule R C M) : LeftComodule R C (Module.Dual R M) where
  coact := P.dualCoact
  coassoc := by
    set b := Module.Free.chooseBasis R M
    have hd : ∀ f, P.dualCoact f = ∑ i, P.matrixElement f (b i) ⊗ₜ[R] b.coord i := fun f => by
      rw [RightComodule.dualCoact, LinearMap.sum_apply]
      rfl
    have hΔ : ∀ f m, comul (R := R) (P.matrixElement f m) =
        ∑ k, P.matrixElement f (b k) ⊗ₜ[R] P.matrixElement (b.coord k) m := by
      intro f m
      have hc := LinearMap.congr_fun P.coassoc m
      simp only [LinearMap.comp_apply] at hc
      have nat : ∀ t : M ⊗[R] C, comul (R := R) (TensorProduct.lid R C (f.rTensor C t)) =
          TensorProduct.lid R (C ⊗[R] C)
            (f.rTensor (C ⊗[R] C) ((comul (R := R) (A := C)).lTensor M t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul m c => simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
            LinearMap.lTensor_tmul, map_smul]
        | add s t hs ht => simp only [map_add, hs, ht]
      have key : ∀ t : M ⊗[R] C, TensorProduct.lid R (C ⊗[R] C) (f.rTensor (C ⊗[R] C)
          (TensorProduct.assoc R M C C (P.coact.rTensor C t))) =
          ∑ k, P.matrixElement f (b k) ⊗ₜ[R] TensorProduct.lid R C ((b.coord k).rTensor C t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
        | tmul m' c =>
          have hr : ∑ k, P.matrixElement f (b k) ⊗ₜ[R]
              TensorProduct.lid R C ((b.coord k).rTensor C (m' ⊗ₜ c)) =
              P.matrixElement f m' ⊗ₜ[R] c := by
            simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.tmul_smul]
            conv_rhs => rw [← b.sum_repr m']
            simp only [RightComodule.matrixElement, map_sum, map_smul, Module.Basis.coord_apply]
            rw [TensorProduct.sum_tmul]
            simp only [TensorProduct.smul_tmul']
          rw [hr, LinearMap.rTensor_tmul, RightComodule.matrixElement]
          generalize P.coact m' = s
          induction s using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.zero_tmul, map_zero]
          | tmul m'' c' => simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul,
              TensorProduct.lid_tmul, TensorProduct.smul_tmul']
          | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
        | add s t hs ht =>
          simp only [map_add, hs, ht, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [RightComodule.matrixElement, nat, ← hc]
      exact key (P.coact m)
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, hd, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      hΔ, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    exact Finset.sum_comm
  counit_coact := by
    set b := Module.Free.chooseBasis R M
    refine LinearMap.ext fun f => ?_
    have key : ∀ m, Coalgebra.counit (R := R) (P.matrixElement f m) = f m := by
      intro m
      have h := congrArg f (LinearMap.congr_fun P.coact_counit m)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [← h, RightComodule.matrixElement]
      generalize P.coact m = t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x c => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          TensorProduct.lid_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul,
          smul_eq_mul, mul_comm]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RightComodule.dualCoact, LinearMap.sum_apply,
      map_sum, map_sum, LinearMap.id_apply]
    conv_rhs => rw [← b.sum_dual_apply_smul_coord f]
    refine Finset.sum_congr rfl fun i _ => ?_
    change TensorProduct.lid R _ ((Coalgebra.counit (R := R) (A := C)).rTensor _
      (P.matrixElement f (b i) ⊗ₜ b.coord i)) = _
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, key]

def LeftComodule.IsUnitary {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [Coalgebra ℂ A] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Coalgebra.UnitaryStructure A) (P : LeftComodule ℂ A E) : Prop :=
  ∀ (x y : E) (a : A), inner ℂ (P.coact x) (a ⊗ₜ[ℂ] y) = inner ℂ (U.bar a ⊗ₜ[ℂ] x) (P.coact y)

def ModuleCat.SimpleIsoClass (B : Type u) [Ring B] : Type (u + 1) :=
  Quotient (isIsomorphicSetoid
    (ObjectProperty.FullSubcategory (C := ModuleCat.{u} B) fun M => IsSimpleModule B M))
