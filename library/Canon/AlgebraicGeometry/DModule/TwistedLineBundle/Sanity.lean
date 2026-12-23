import Canon.AlgebraicGeometry.DModule.TwistedLineBundle
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open CategoryTheory

open scoped Manifold ContDiff

universe u

namespace AlgebraicGeometry.IndLineBundle

variable {A : ℕ → CommRingCat.{u}} {f : ∀ n, A (n + 1) ⟶ A n} (P : IndLineBundle A f)

/-- On a nonzero ring no `L_n` is zero: the zero module is not a line bundle.
Catalogue: rt-def-line-bundle. -/
theorem nontrivial_L (n : ℕ) [Nontrivial (A n)] : Nontrivial (P.L n) := by
  have := P.invertible n
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact one_ne_zero (FaithfulSMul.eq_of_smul_eq_smul (α := P.L n) (m₁ := (1 : A n)) (m₂ := 0)
    fun _ => Subsingleton.elim _ _)

/-- A free `L_n` has rank one.
Catalogue: rt-def-line-bundle. -/
theorem finrank_L_of_free (n : ℕ) [Nontrivial (A n)] [Module.Free (A n) (P.L n)] :
    Module.finrank (A n) (P.L n) = 1 := by
  have := P.invertible n
  exact Module.Invertible.finrank_eq_one (R := A n) (M := P.L n)

end AlgebraicGeometry.IndLineBundle

namespace AlgebraicGeometry.IndLineBundle

variable (R : CommRingCat.{u})

/-- The constant tower `R ← R ← ⋯` (identity transitions), presenting `X = Spec R`.
Catalogue: rt-def-line-bundle. -/
abbrev constTower : ℕ → CommRingCat.{u} := fun _ => R

/-- The identity transition maps of the constant tower.
Catalogue: rt-def-line-bundle. -/
abbrev constMaps : ∀ n, constTower R (n + 1) ⟶ constTower R n := fun _ => 𝟙 R

/-- The line bundle on `X = Spec R` (constant tower) given by an invertible `R`-module `M`:
`L_n = M`, transitions the canonical `R ⊗_R M ≅ M`.
Catalogue: rt-def-line-bundle. -/
def const (M : ModuleCat.{u} R) [Module.Invertible R M] :
    IndLineBundle (constTower R) (constMaps R) where
  L _ := M
  invertible _ := inferInstance
  transition _ := (ModuleCat.extendScalarsId R).app M

/-- Characterisation (`X = Spec R`): every invertible `R`-module `M` is a line bundle on the
constant tower, with `L_0 ≅ M`.
Catalogue: rt-def-line-bundle. -/
theorem exists_const_L_zero_iso (M : ModuleCat.{u} R) [Module.Invertible R M] :
    ∃ P : IndLineBundle (constTower R) (constMaps R), Nonempty (P.L 0 ≅ M) :=
  ⟨const R M, ⟨Iso.refl _⟩⟩

/-- Characterisation (`X = Spec R`): on the constant tower the transitions identify every
`L_n` with `L_0`, so a line bundle is one invertible `R`-module.
Catalogue: rt-def-line-bundle. -/
theorem nonempty_L_iso_L_zero (P : IndLineBundle (constTower R) (constMaps R)) (n : ℕ) :
    Nonempty (P.L n ≅ P.L 0) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    exact ⟨((ModuleCat.extendScalarsId R).app (P.L (n + 1))).symm ≪≫ P.transition n ≪≫ ih.some⟩

end AlgebraicGeometry.IndLineBundle

namespace Algebra.DiffOpRing

/-- Non-instance: `M_2(k)` over the diagonal `k × k`, with `E_{01}` of order `≤ 1`, is not a ring of
differential operators: `[diag(1,0), E_{01}] = E_{01}` is not of order `0`.
Catalogue: rt-def-sheaf-rings-differential-operators. -/
theorem not_matrix (k : Type*) [Field k] :
    ¬ ∃ P : DiffOpRing k (k × k) (Matrix (Fin 2) (Fin 2) k),
      (∀ a : k × k, P.ι a = Matrix.diagonal ![a.1, a.2]) ∧ Matrix.single 0 1 1 ∈ P.F 1 := by
  rintro ⟨P, hι, hx⟩
  have h := P.commutator_mem 0 (1, 0) _ hx
  rw [P.zero_eq] at h
  obtain ⟨b, hb⟩ := h
  have h01 := congr_fun (congr_fun hb 0) 1
  simp only [Fin.isValue, AlgHom.toLinearMap_apply, hι, Nat.succ_eq_add_one, Nat.reduceAdd,
    ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne, Matrix.sub_apply,
    Matrix.mul_single_apply_same, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, mul_one,
    Matrix.mul_diagonal, Matrix.single_apply_same, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, sub_zero] at h01

/-- Degenerate case: `O_X` itself, with the constant filtration `Λ_i = O_X`, is a ring of
differential operators (all of order `0`).
Catalogue: rt-def-sheaf-rings-differential-operators. -/
theorem nonempty_self (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    Nonempty (DiffOpRing R A A) :=
  ⟨{ ι := AlgHom.id R A
     F := fun _ => ⊤
     mono := monotone_const
     mul_le := fun _ _ => le_top
     exhaustive := fun _ => ⟨0, Submodule.mem_top⟩
     zero_eq := by rw [AlgHom.toLinearMap_id, LinearMap.range_id]
     commutator_mem := fun _ _ _ _ => Submodule.mem_top
     fg_gr := fun _ => ⟨∅, by simp, le_sup_right⟩
     gen := fun _ => le_sup_right }⟩

end Algebra.DiffOpRing

namespace Algebra.AnalyticDiffOpRing

/-- Test, stated (not proved): on the Stein manifold `N = ℂ`, the ring `D_ℂ` of Grothendieck
differential operators on the entire functions `C^ω(ℂ, ℂ)`, filtered by order
(`Λ_i` = order `≤ i`) and with `ι = diffOpOfFun`, is an `AnalyticDiffOpRing`.
Catalogue: rt-def-sheaf-rings-differential-operators. -/
def EntireDiffOpTest : Prop :=
  ∃ P : AnalyticDiffOpRing 𝓘(ℂ, ℂ) ℂ (diffOp ℂ C^ω⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯),
    P.ι = diffOpOfFun ℂ C^ω⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯ ∧
    ∀ (i : ℕ) (x : diffOp ℂ C^ω⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯), x ∈ P.F i ↔
      (x : Module.End ℂ C^ω⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯) ∈
        diffOpOrderLT (AlgHom.id ℂ C^ω⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯) (i + 1)

end Algebra.AnalyticDiffOpRing

namespace Module

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- `D_{O_X} = D_X`: for `L = A` the order filtration of `D_L` is that of `D_X`.
Catalogue: rt-con-differential-operators-acting-line-bundle. -/
theorem mem_diffOpOrderLT_self_iff (n : ℕ) (P : Module.End k A) :
    P ∈ diffOpOrderLT k A A n ↔ P ∈ Algebra.diffOpOrderLT (AlgHom.id k A) n := by
  induction n generalizing P with
  | zero => simp only [diffOpOrderLT, Submodule.mem_bot, Algebra.diffOpOrderLT_zero]
  | succ n ih =>
    rw [Algebra.mem_diffOpOrderLT_succ]
    refine forall_congr' fun a => ?_
    rw [← ih]
    convert Iff.rfl using 2
    ext x
    simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Module.End.mul_apply,
      DistribSMul.toLinearMap_apply, smul_eq_mul]

/-- `D_{O_X} = D_X`: for `L = A` the Diff-algebra `D_L` is Canon's `D_X`.
Catalogue: rt-con-differential-operators-acting-line-bundle. -/
theorem diffOp_self : diffOp k A A = Algebra.diffOp k A := by
  have mono : Monotone (diffOpOrderLT k A A) := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact bot_le
    | succ n ih => exact fun P hP a => ih (hP a)
  have mono' : Monotone (Algebra.diffOpOrderLT (AlgHom.id k A)) := fun m n h P hP =>
    (mem_diffOpOrderLT_self_iff k A n P).1 (mono h ((mem_diffOpOrderLT_self_iff k A m P).2 hP))
  ext P
  show (∃ n, P ∈ diffOpOrderLT k A A n) ↔ P ∈ ⨆ n, Algebra.diffOpOrderLT (AlgHom.id k A) n
  rw [Submodule.mem_iSup_of_directed _ mono'.directed_le]
  exact exists_congr fun n => mem_diffOpOrderLT_self_iff k A n P

/-- Operators of order `< 1` on `L` are exactly the `A`-linear ones.
Catalogue: rt-con-differential-operators-acting-line-bundle. -/
theorem mem_diffOpOrderLT_one_iff {L : Type*} [AddCommGroup L] [Module A L] [Module k L]
    [IsScalarTower k A L] (P : Module.End k L) :
    P ∈ diffOpOrderLT k A L 1 ↔ ∀ (a : A) (l : L), P (a • l) = a • P l := by
  show (∀ a : A, _ ∈ diffOpOrderLT k A L 0) ↔ _
  simp only [diffOpOrderLT, Submodule.mem_bot, sub_eq_zero, LinearMap.ext_iff,
    Module.End.mul_apply, DistribSMul.toLinearMap_apply]

end Module

namespace Algebra.TwistedDiffOp

variable {k A Λ : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring Λ] [Algebra k Λ]
  [Module.Projective A (Derivation k A A)] [Module.Finite A (Derivation k A A)]
  (T : TwistedDiffOp k A Λ)

/-- Every vector field `ξ` is the commutator with `O_X` of an operator of order `≤ 1`:
`[x, ι a] = ι(ξ a)` for some `x ∈ Λ_1`.
Catalogue: rt-def-twisted-differential-operators. -/
theorem exists_commutator (ξ : Derivation k A A) (a : A) :
    ∃ x ∈ T.F 1, x * T.ι a - T.ι a * x = T.ι (ξ a) := by
  obtain ⟨x, hx⟩ := (T.mem_pow_iff 1 (SymmetricAlgebra.ι A _ ξ)).1
    (by rw [pow_one]; exact LinearMap.mem_range_self _ ξ)
  exact ⟨x, x.2, T.commutator_ι x ξ a hx⟩

/-- Non-instance: a commutative `Λ` with `O_X ↪ Λ` is a tdo only if `X` has no vector fields
(so `Sym_A Θ_X = O(T^*X)` is not a tdo).
Catalogue: rt-def-twisted-differential-operators. -/
theorem eq_zero_of_commute (hΛ : ∀ x y : Λ, x * y = y * x) (hι : Function.Injective T.ι)
    (ξ : Derivation k A A) (a : A) : ξ a = 0 := by
  obtain ⟨x, hx⟩ := (T.mem_pow_iff 1 (SymmetricAlgebra.ι A _ ξ)).1
    (by rw [pow_one]; exact LinearMap.mem_range_self _ ξ)
  have h := T.commutator_ι x ξ a hx
  rw [hΛ (x : Λ) (T.ι a), sub_self] at h
  exact hι (h.symm.trans (map_zero _).symm)

end Algebra.TwistedDiffOp

namespace Algebra

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- `D_X` itself is a coherent `D_X`-module.
Catalogue: rt-def-coherent-d-module. -/
theorem coherentDModule_diffOp : coherentDModule k A (ModuleCat.of (diffOp k A) (diffOp k A)) :=
  Module.Finite.self _

/-- The cyclic `D_U`-module `(D_Y)_U = D_U / D_U Θ_{U/Y}` (any affine groupoid) is coherent.
Catalogue: rt-def-coherent-d-module. -/
theorem coherentDModule_stackDiffOp {B : Type u} [CommRing B] [Algebra k B]
    (G : AffineReflexiveGraph k A B) :
    coherentDModule k A (ModuleCat.of (diffOp k A) G.StackDModule) := by
  refine ⟨⟨{Submodule.Quotient.mk 1}, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hP : (Submodule.Quotient.mk P : G.StackDModule) = P • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hP]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_singleton_self _)))

/-- `O_X`, with `D_X` acting tautologically, is `O`-coherent.
Catalogue: rt-def-d-module-coherent-o-x. -/
theorem oCoherentDModule_self : oCoherentDModule k A (ModuleCat.of (diffOp k A) A) := by
  refine ⟨⟨{(1 : A)}, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  have hx : x = (show A from x) •
      (show (ModuleCat.restrictScalars (diffOpOfFun k A).toRingHom).obj
        (ModuleCat.of (diffOp k A) A) from (1 : A)) := (mul_one (show A from x)).symm
  rw [hx]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_singleton_self _)))

/-- An `O`-coherent `D_X`-module is coherent.
Catalogue: rt-def-d-module-coherent-o-x. -/
theorem coherentDModule_of_oCoherentDModule (M : ModuleCat.{u} (diffOp k A))
    (h : oCoherentDModule k A M) : coherentDModule k A M := by
  obtain ⟨s, hs⟩ := h.fg_top
  refine ⟨⟨s, Submodule.eq_top_iff'.2 fun m => ?_⟩⟩
  have key : ∀ x ∈ Submodule.span A (s : Set ((ModuleCat.restrictScalars
      (diffOpOfFun k A).toRingHom).obj M)), (show M from x) ∈
      Submodule.span (diffOp k A) (show Set M from (s : Set ((ModuleCat.restrictScalars
      (diffOpOfFun k A).toRingHom).obj M))) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ (diffOpOfFun k A a) hx
  exact key m (hs.ge trivial)

namespace AffineReflexiveGraph

/-- The trivial groupoid `U ⇉ U`, presenting `Y = U`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def refl : AffineReflexiveGraph k A A :=
  ⟨AlgHom.id k A, AlgHom.id k A, AlgHom.id k A, fun _ => rfl, fun _ => rfl,
    RingHom.Smooth.id A⟩

/-- The pair groupoid `U × U ⇉ U` of a smooth `U`, presenting `Y = Spec k`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def pair [Algebra.Smooth k A] : AffineReflexiveGraph k A (TensorProduct k A A) where
  s := Algebra.TensorProduct.includeRight
  t := Algebra.TensorProduct.includeLeft
  e := Algebra.TensorProduct.lmul' k
  e_s _ := by
    simp only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lmul'_apply_tmul,
      one_mul]
  e_t _ := by
    simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lmul'_apply_tmul,
      mul_one]
  s_smooth := by
    have hl : (Algebra.TensorProduct.includeLeft : A →ₐ[k] TensorProduct k A A).toRingHom.Smooth :=
      RingHom.smooth_algebraMap.2 inferInstance
    have he : (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k A A).toRingHom =
        (Algebra.TensorProduct.comm k A A).toRingHom.comp
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] TensorProduct k A A).toRingHom := by
      ext a
      simp
    rw [he]
    exact hl.comp (RingHom.Smooth.of_bijective (Algebra.TensorProduct.comm k A A).bijective)

/-- For `Y = U`: `Θ_{U/Y} = 0`, so `(D_Y)_U = D_U`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem diffOpIdeal_refl : (refl k A).diffOpIdeal = ⊥ :=
  Submodule.span_eq_bot.2 fun _ ⟨δ, hδ⟩ =>
    Subtype.ext (hδ.trans (LinearMap.ext fun a => δ.map_s a))

/-- For `Y = Spec k`: every vector field on `U` is tangent to the fibres of `U → Y`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem mem_relTangent_pair [Algebra.Smooth k A] (ξ : Derivation k A A) :
    (ξ : Module.End k A) ∈ (pair k A).relTangent := by
  refine ⟨⟨_root_.TensorProduct.lift ((LinearMap.mul k A).comp (ξ : A →ₗ[k] A)), fun x y => ?_,
    fun a => ?_⟩, ?_⟩
  · induction x using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp
      | tmul a' b' =>
        simp only [pair, Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.lift.tmul,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mul_apply', Derivation.coeFn_coe,
          Derivation.leibniz, smul_eq_mul, Algebra.TensorProduct.lmul'_apply_tmul]
        ring
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; ring
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; ring
  · simp [pair]
  · ext a
    simp [pair]

/-- For `Y = U`: the symbol ideal vanishes, so `(P_Y)_U = Sym_A Θ_U = O(T^*U)`.
Catalogue: rt-con-algebra-symbols-stack. -/
theorem symbolIdeal_refl : (refl k A).symbolIdeal = ⊥ := by
  refine Ideal.span_eq_bot.2 fun x ⟨ξ, ⟨δ, hδ⟩, hx⟩ => ?_
  have hξ : ξ = 0 := Derivation.ext fun a => by
    simpa only [Derivation.coe_zero, Pi.zero_apply, Derivation.coeFn_coe] using
      (LinearMap.congr_fun hδ a).trans (δ.map_s a)
  rw [hx, hξ, map_zero]

/-- For `Y = Spec k`: every vector field `ξ` has zero symbol in `(P_Y)_U` (`T^*Y ×_Y U = U`).
Catalogue: rt-con-algebra-symbols-stack. -/
theorem symbol_mk_ι_pair [Algebra.Smooth k A] (ξ : Derivation k A A) :
    Ideal.Quotient.mk (pair k A).symbolIdeal (SymmetricAlgebra.ι A _ ξ) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨ξ, mem_relTangent_pair k A ξ, rfl⟩)

/-- For `Y = U`: every element of `D_U` normalises `D_U Θ_{U/Y} = 0`, so `D̃_U = D_U`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem diffOpNormalizer_refl : (refl k A).diffOpNormalizer = ⊤ := by
  refine _root_.eq_top_iff.2 ?_
  intro P _
  show ∀ Q ∈ (refl k A).diffOpIdeal, Q * P ∈ (refl k A).diffOpIdeal
  intro Q hQ
  rw [diffOpIdeal_refl] at hQ ⊢
  rw [(Submodule.mem_bot _).1 hQ, zero_mul]
  exact zero_mem _

/-- For `Y = U`: the algebra `D̃_U / D_U Θ_{U/Y}` is `D_U` itself, as a ring.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem nonempty_stackDiffOpAlgebra_refl_ringEquiv :
    Nonempty ((refl k A).StackDiffOpAlgebra ≃+* diffOp k A) := by
  have key (R : diffOpNormalizerOf (refl k A).diffOpIdeal) :
      R ∈ normalizerIdealOf (refl k A).diffOpIdeal ↔ (R : diffOp k A) ∈ (refl k A).diffOpIdeal := by
    rw [normalizerIdealOf, TwoSidedIdeal.mem_mk']
    rfl
  have hbot (x : diffOp k A) : x ∈ (refl k A).diffOpIdeal ↔ x = 0 := by
    rw [diffOpIdeal_refl, Submodule.mem_bot]
  let f := RingCon.lift (refl k A).normalizerIdeal.ringCon
    (refl k A).diffOpNormalizer.subtype fun P Q h => by
      rw [TwoSidedIdeal.rel_iff] at h
      exact sub_eq_zero.1 ((hbot _).1 ((key (P - Q)).1 h))
  refine ⟨RingEquiv.ofBijective f ⟨fun x y hxy => ?_, fun P => ?_⟩⟩
  · revert hxy
    refine Quotient.inductionOn₂' x y fun P Q hPQ => ?_
    have hPQ' : (P : diffOp k A) = Q := hPQ
    refine Quotient.sound' ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
    exact (key (P - Q)).2 ((hbot _).2 (sub_eq_zero.2 hPQ'))
  · have hP : P ∈ (refl k A).diffOpNormalizer := by
      rw [diffOpNormalizer_refl]
      trivial
    exact ⟨RingCon.toQuotient ⟨P, hP⟩, rfl⟩

variable {k A} {B : Type u} [CommRing B] [Algebra k B]

/-- `D_U Θ_{U/Y} ⊆ D̃_U`: the left ideal normalises itself, so it is a two-sided ideal of `D̃_U`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem mem_diffOpNormalizer_of_mem (G : AffineReflexiveGraph k A B) {P : diffOp k A}
    (hP : P ∈ G.diffOpIdeal) : P ∈ G.diffOpNormalizer :=
  fun Q _ => G.diffOpIdeal.smul_mem Q hP

/-- `D̃_U / D_U Θ_{U/Y}` is the opposite of `End_{D_U}(D_U / D_U Θ_{U/Y})`: the class of `x ∈ D̃_U`
acts on `(D_Y)_U` by right multiplication, `P mod I ↦ P x mod I`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem exists_stackDiffOpAlgebra_ringEquiv_endOp
    (G : AffineReflexiveGraph k A B) :
    ∃ e : G.StackDiffOpAlgebra ≃+* (Module.End (diffOp k A) G.StackDModule)ᵐᵒᵖ,
      ∀ (x : G.diffOpNormalizer) (P : diffOp k A),
        (e (G.normalizerIdeal.ringCon.mk' x)).unop (Submodule.Quotient.mk P)
          = Submodule.Quotient.mk (P * (x : diffOp k A)) := by
  have gen : ∀ {R : Type u} [Ring R] (I : Submodule R R) (N : Subring R) (J : TwoSidedIdeal N),
      (∀ x : N, x ∈ J ↔ (x : R) ∈ I) → (∀ x : N, ∀ Q ∈ I, Q * (x : R) ∈ I) →
      (∀ P : R, (∀ Q ∈ I, Q * P ∈ I) → P ∈ N) →
      ∃ e : J.ringCon.Quotient ≃+* (Module.End R (R ⧸ I))ᵐᵒᵖ, ∀ (x : N) (P : R),
        (e (J.ringCon.mk' x)).unop (Submodule.Quotient.mk P) =
          Submodule.Quotient.mk (P * x) := by
    intro R _ I N J hJ hN hN'
    let r : N → Module.End R (R ⧸ I) := fun x =>
      Submodule.mapQ I I (LinearMap.toSpanSingleton R R (x : R)) fun Q hQ => hN x Q hQ
    have hr (x : N) (P : R) :
        r x (Submodule.Quotient.mk P) = Submodule.Quotient.mk (P * (x : R)) := rfl
    have hext {f g : Module.End R (R ⧸ I)}
        (h : ∀ P, f (Submodule.Quotient.mk P) = g (Submodule.Quotient.mk P)) : f = g :=
      Submodule.linearMap_qext I (LinearMap.ext h)
    let φ : N →+* (Module.End R (R ⧸ I))ᵐᵒᵖ :=
      { toFun := fun x => MulOpposite.op (r x)
        map_one' := congrArg MulOpposite.op (hext fun P =>
          congrArg Submodule.Quotient.mk (mul_one P))
        map_mul' := fun x y => by
          rw [← MulOpposite.op_mul]
          exact congrArg MulOpposite.op (hext fun P =>
            congrArg Submodule.Quotient.mk (mul_assoc P (x : R) y).symm)
        map_zero' := congrArg MulOpposite.op (hext fun P =>
          (congrArg Submodule.Quotient.mk (mul_zero P)).trans (Submodule.Quotient.mk_zero I))
        map_add' := fun x y => by
          rw [← MulOpposite.op_add]
          exact congrArg MulOpposite.op (hext fun P =>
            (congrArg Submodule.Quotient.mk (mul_add P (x : R) y)).trans
              (Submodule.Quotient.mk_add I)) }
    let ψ := RingCon.lift J.ringCon φ fun x y h => by
      rw [TwoSidedIdeal.rel_iff] at h
      refine congrArg MulOpposite.op (hext fun P => ?_)
      rw [hr, hr, Submodule.Quotient.eq, ← mul_sub]
      exact I.smul_mem P ((hJ _).1 h)
    have hinj : Function.Injective ψ := by
      intro a b hab
      revert hab
      refine Quotient.inductionOn₂' a b fun x y hxy => ?_
      have hxy' : φ x = φ y := hxy
      have h1 : r x (Submodule.Quotient.mk 1) = r y (Submodule.Quotient.mk 1) :=
        congrArg (fun g => (MulOpposite.unop g) (Submodule.Quotient.mk 1)) hxy'
      rw [hr, hr, one_mul, one_mul, Submodule.Quotient.eq] at h1
      exact Quotient.sound' ((TwoSidedIdeal.rel_iff _ _ _).2 ((hJ _).2 h1))
    have hsurj : Function.Surjective ψ := by
      intro g
      obtain ⟨x0, hx0⟩ := Submodule.Quotient.mk_surjective I (g.unop (Submodule.Quotient.mk 1))
      have hg (P : R) : g.unop (Submodule.Quotient.mk P) = Submodule.Quotient.mk (P * x0) := by
        have e1 := map_smul g.unop P (Submodule.Quotient.mk 1)
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ← hx0,
          ← Submodule.Quotient.mk_smul, smul_eq_mul] at e1
        exact e1
      have hx0N : x0 ∈ N := hN' x0 fun Q hQ => by
        rw [← Submodule.Quotient.mk_eq_zero, ← hg, (Submodule.Quotient.mk_eq_zero I).2 hQ,
          map_zero]
      refine ⟨RingCon.toQuotient ⟨x0, hx0N⟩, ?_⟩
      apply MulOpposite.unop_injective
      exact hext fun P => (hg P).symm
    exact ⟨RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun x P => rfl⟩
  have key (R : diffOpNormalizerOf G.diffOpIdeal) :
      R ∈ normalizerIdealOf G.diffOpIdeal ↔ (R : diffOp k A) ∈ G.diffOpIdeal := by
    rw [normalizerIdealOf, TwoSidedIdeal.mem_mk']
    rfl
  exact gen G.diffOpIdeal G.diffOpNormalizer G.normalizerIdeal key (fun x => x.2) fun _ h => h

/-- The image of `D_U Θ_{U/Y} ⊆ D̃_U` under `D̃_U → D_U` is the left ideal `D_U Θ_{U/Y}` itself.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem image_normalizerIdeal_eq_diffOpIdeal
    (G : AffineReflexiveGraph k A B) :
    Subtype.val '' {x : G.diffOpNormalizer | x ∈ G.normalizerIdeal}
      = (G.diffOpIdeal : Set (diffOp k A)) := by
  have key (R : diffOpNormalizerOf G.diffOpIdeal) :
      R ∈ normalizerIdealOf G.diffOpIdeal ↔ (R : diffOp k A) ∈ G.diffOpIdeal := by
    rw [normalizerIdealOf, TwoSidedIdeal.mem_mk']
    rfl
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).1 hx
  · intro hP
    exact ⟨⟨P, mem_diffOpNormalizer_of_mem G hP⟩, (key _).2 hP, rfl⟩

/-- Untwisted case: `D_{Y,L^0} = D_Y` on the atlas.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
theorem twistedDiffOpIdeal_zero (G : AffineReflexiveGraph k A B) (g : Bˣ) (hg : G.e g = 1) :
    G.twistedDiffOpIdeal g hg 0 = G.diffOpIdeal := by
  simp only [twistedDiffOpIdeal, diffOpIdeal, relTangent, zero_smul,
    LinearMap.mulLeft_zero_eq_zero, sub_zero]
  rfl

/-- Trivial descent datum: the line bundle `O_Y` (`g = 1`) gives `D_{Y,O^c} = D_Y` on the atlas,
since `δ(1) = 0` for every vertical `δ`.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
theorem twistedDiffOpIdeal_one (G : AffineReflexiveGraph k A B) (c : k) :
    G.twistedDiffOpIdeal 1 (map_one G.e) c = G.diffOpIdeal := by
  have h (δ : G.VerticalDerivation) : δ.toLinearMap ((1 : Bˣ) : B) = 0 := by
    rw [Units.val_one, ← map_one G.s]
    exact δ.map_s 1
  simp only [twistedDiffOpIdeal, diffOpIdeal, relTangent, h, smul_zero,
    LinearMap.mulLeft_zero_eq_zero, sub_zero]
  rfl

/-- Untwisted case: the atlas algebra of `D_{Y,L^0}` is that of `D_Y`, as a ring.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
theorem nonempty_twistedStackDiffOpAlgebra_zero_ringEquiv (G : AffineReflexiveGraph k A B)
    (g : Bˣ) (hg : G.e g = 1) :
    Nonempty (G.TwistedStackDiffOpAlgebra g hg 0 ≃+* G.StackDiffOpAlgebra) := by
  change Nonempty ((normalizerIdealOf (G.twistedDiffOpIdeal g hg 0)).ringCon.Quotient ≃+*
    (normalizerIdealOf G.diffOpIdeal).ringCon.Quotient)
  rw [twistedDiffOpIdeal_zero]
  exact ⟨RingEquiv.refl _⟩

/-- Trivial descent datum: for `L = O_Y` (`g = 1`) the atlas algebra of `D_{Y,O^c}` is that of
`D_Y`, as a ring.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
theorem nonempty_twistedStackDiffOpAlgebra_one_ringEquiv (G : AffineReflexiveGraph k A B)
    (c : k) :
    Nonempty (G.TwistedStackDiffOpAlgebra 1 (map_one G.e) c ≃+* G.StackDiffOpAlgebra) := by
  change Nonempty ((normalizerIdealOf (G.twistedDiffOpIdeal 1 (map_one G.e) c)).ringCon.Quotient ≃+*
    (normalizerIdealOf G.diffOpIdeal).ringCon.Quotient)
  rw [twistedDiffOpIdeal_one]
  exact ⟨RingEquiv.refl _⟩

/-- Sign of the twist: an invariant section `f` of `L^c` on `U` (`ξ_δ f = c δ(g) f` for every
vertical `δ`, the linearisation of `t^* f = g^c s^* f`) gives a `D_U`-linear map
`D_{Y,L^c} → O_U`, `1 ↦ f`.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
theorem exists_twistedStackDModule_map (G : AffineReflexiveGraph k A B) (g : Bˣ)
    (hg : G.e g = 1) (c : k) (f : A)
    (hf : ∀ δ : G.VerticalDerivation, δ.toLinearMap (G.t f) = c • δ.toLinearMap g * f) :
    ∃ φ : G.TwistedStackDModule g hg c →ₗ[diffOp k A] A,
      φ (Submodule.Quotient.mk 1) = f := by
  let ev : diffOp k A →ₗ[diffOp k A] A := LinearMap.toSpanSingleton (diffOp k A) A f
  have hle : G.twistedDiffOpIdeal g hg c ≤ LinearMap.ker ev := by
    refine Submodule.span_le.2 fun P ⟨δ, hδ⟩ => ?_
    change (P : Module.End k A) f = 0
    rw [hδ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, hf δ, sub_self]
  have hlift (P Q : diffOp k A) (h : (G.twistedDiffOpIdeal g hg c).quotientRel P Q) :
      (P : Module.End k A) f = (Q : Module.End k A) f :=
    sub_eq_zero.1 (LinearMap.mem_ker.1 (hle ((Submodule.quotientRel_def _).1 h)))
  exact ⟨{ toFun := fun x => Quotient.liftOn' x (fun P => (P : Module.End k A) f) hlift
           map_add' := fun x y => Quotient.inductionOn₂' x y fun _ _ => rfl
           map_smul' := fun P x => Quotient.inductionOn' x fun _ => rfl }, rfl⟩

end AffineReflexiveGraph

section NonInstances

open Polynomial

/-- Non-instance: `∏_ℕ D_X` is not a coherent `D_X`-module, for `X = Spec ℚ` over `ℚ`
(`D_X = End_ℚ(ℚ) ≅ ℚ`, so a coherent `D_X`-module is finite-dimensional over `ℚ`).
Catalogue: rt-def-coherent-d-module. -/
theorem not_coherentDModule_pi :
    ¬ coherentDModule ℚ ℚ (ModuleCat.of (diffOp ℚ ℚ) (ℕ → diffOp ℚ ℚ)) := by
  intro h
  have h1 : Module.Finite (diffOp ℚ ℚ) (ℕ → diffOp ℚ ℚ) := h
  have h2 : Module.Finite ℚ (ℕ → diffOp ℚ ℚ) := Module.Finite.trans (diffOp ℚ ℚ) _
  let π : (ℕ → diffOp ℚ ℚ) →ₗ[ℚ] (ℕ → ℚ) := LinearMap.pi fun i =>
    LinearMap.applyₗ (1 : ℚ) ∘ₗ (diffOp ℚ ℚ).val.toLinearMap ∘ₗ LinearMap.proj i
  have hπ : Function.Surjective π := fun v =>
    ⟨fun i => algebraMap ℚ (diffOp ℚ ℚ) (v i), funext fun i => by simp [π]⟩
  have h3 : Module.Finite ℚ (ℕ → ℚ) := Module.Finite.of_surjective π hπ
  have h4 : Module.Finite ℚ (ℕ →₀ ℚ) :=
    Module.Finite.of_injective (Finsupp.lcoeFun (R := ℚ)) DFunLike.coe_injective
  exact Infinite.not_finite (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)))

/-- Non-instance: `D_{𝔸¹}` is not `O`-coherent (it is coherent, by `coherentDModule_diffOp`):
finitely many operators over `ℚ[x]` have bounded order, but `∂^N` has order exactly `N`.
Catalogue: rt-def-d-module-coherent-o-x. -/
theorem not_oCoherentDModule_diffOp :
    ¬ oCoherentDModule ℚ ℚ[X] (ModuleCat.of (diffOp ℚ ℚ[X]) (diffOp ℚ ℚ[X])) := by
  intro h
  have mono : Monotone (diffOpOrderLT (AlgHom.id ℚ ℚ[X])) := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      exact fun P hP => (mem_diffOpOrderLT_succ _ _ _).2 fun b =>
        ih ((mem_diffOpOrderLT_succ _ _ _).1 hP b)
  have hd : (derivative : Module.End ℚ ℚ[X]) ∈ diffOp ℚ ℚ[X] :=
    Submodule.mem_iSup_of_mem 2 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b =>
      (mem_diffOpOrderLT_succ _ _ _).2 fun c => by
        rw [diffOpOrderLT_zero, Submodule.mem_bot]
        refine LinearMap.ext fun f => ?_
        simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
          derivative_mul]
        ring
  have hnot (m : ℕ) :
      (derivative : Module.End ℚ ℚ[X]) ^ m ∉ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) m := by
    induction m with
    | zero =>
      rw [pow_zero, diffOpOrderLT_zero, Submodule.mem_bot]
      exact one_ne_zero
    | succ m ih =>
      intro hm
      have h1 := (mem_diffOpOrderLT_succ _ _ _).1 hm X
      have h2 : diffOpCommutator (AlgHom.id ℚ ℚ[X]) (derivative ^ (m + 1)) X =
          ((m + 1 : ℕ) : ℚ) • (derivative : Module.End ℚ ℚ[X]) ^ m := by
        refine LinearMap.ext fun f => ?_
        simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          Module.End.pow_apply, LinearMap.smul_apply]
        rw [mul_comm X f, iterate_derivative_mul_X, mul_comm, add_sub_cancel_left,
          Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]
      rw [h2] at h1
      apply ih
      have h3 := Submodule.smul_of_tower_mem _ ((m + 1 : ℕ) : ℚ)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3
  obtain ⟨s, hs⟩ := h.fg_top
  have hb (x) (_ : x ∈ s) : ∃ n, ((show diffOp ℚ ℚ[X] from x) : Module.End ℚ ℚ[X]) ∈
      diffOpOrderLT (AlgHom.id ℚ ℚ[X]) n :=
    (Submodule.mem_iSup_of_directed _ mono.directed_le).1 (show diffOp ℚ ℚ[X] from x).2
  choose! n hn using hb
  have hle (x : (ModuleCat.restrictScalars (diffOpOfFun ℚ ℚ[X]).toRingHom).obj
      (ModuleCat.of (diffOp ℚ ℚ[X]) (diffOp ℚ ℚ[X]))) (hx : x ∈ Submodule.span ℚ[X] (s : Set _)) :
      ((show diffOp ℚ ℚ[X] from x) : Module.End ℚ ℚ[X]) ∈
        diffOpOrderLT (AlgHom.id ℚ ℚ[X]) (s.sup n) := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact mono (Finset.le_sup hx) (hn x hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      exact LinearMap.ext fun _ => rfl
  exact hnot (s.sup n) (hle ⟨_, pow_mem hd (s.sup n)⟩ (by rw [hs]; trivial))

end NonInstances

end Algebra

namespace AlgebraicGeometry.ArtinStack

/-- A presentation with `src = tgt` (e.g. the trivial presentation `U ⇉ U` of `Y = U`) gives
image `0` of `Θ_{U/Y} → Θ_U` on global sections, so `(D_Y)_U = D_U`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem diffOpIdeal_toAffineReflexiveGraph_of_src_eq_tgt {k : Type u} [CommRing k]
    (𝒳 : ArtinStack (Spec (CommRingCat.of k))) [IsAffine 𝒳.obj] [IsAffine 𝒳.arr]
    (h : 𝒳.src = 𝒳.tgt) : 𝒳.toAffineReflexiveGraph.diffOpIdeal = ⊥ :=
  Submodule.span_eq_bot.2 fun _ ⟨δ, hδ⟩ => Subtype.ext (hδ.trans (LinearMap.ext fun a => by
    show δ.toLinearMap (𝒳.tgt.appTop.hom a) = 0
    rw [← h]
    exact δ.map_s a))

end AlgebraicGeometry.ArtinStack

namespace AlgebraicGeometry.IndLineBundle.Prep

open Submodule Polynomial

/-- `ℤ[√-5]`. -/
abbrev ZSqrtNegFive := ℤ√(-5)

/-- `ℤ[√-5]` has no zero divisors (its norm `a² + 5b²` vanishes only at `0`). -/
instance instNoZeroDivisorsZSqrtNegFive : NoZeroDivisors ZSqrtNegFive where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn := congr_arg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero] at hn
    have key (z : ZSqrtNegFive) (hz : z.norm = 0) : z = 0 := by
      rw [Zsqrtd.norm_def] at hz
      have h1 : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
      have h2 : z.re = 0 := by rw [h1] at hz; nlinarith [mul_self_nonneg z.re]
      exact Zsqrtd.ext h2 h1
    exact hn.imp (key x) (key y)

/-- `ℤ[√-5]` is a domain. -/
instance instIsDomainZSqrtNegFive : IsDomain ZSqrtNegFive := NoZeroDivisors.to_isDomain _

/-- The fraction field `ℚ(√-5)`. -/
abbrev ZSqrtNegFiveFrac := FractionRing ZSqrtNegFive

/-- `ℤ[√-5] → ℚ(√-5)`. -/
local notation "ι₅" => algebraMap ZSqrtNegFive ZSqrtNegFiveFrac

/-- The ideal `(2, 1 + √-5)`, as a fractional ideal. -/
noncomputable def negFiveIdeal : Submodule ZSqrtNegFive ZSqrtNegFiveFrac :=
  span ZSqrtNegFive {ι₅ 2, ι₅ ⟨1, 1⟩}

/-- `(2, 1 + √-5)² = (2)`. -/
theorem negFiveIdeal_mul_self :
    negFiveIdeal * negFiveIdeal = span ZSqrtNegFive {ι₅ 2} := by
  have h2 : ι₅ 2 ∈ negFiveIdeal := subset_span (by simp)
  have h1 : ι₅ ⟨1, 1⟩ ∈ negFiveIdeal := subset_span (by simp)
  apply le_antisymm
  · rw [negFiveIdeal, span_mul_span, span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [SetLike.mem_coe, mem_span_singleton]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨2, by dsimp only; rw [Algebra.smul_def]⟩
    · exact ⟨⟨1, 1⟩, by dsimp only; rw [Algebra.smul_def, mul_comm]⟩
    · exact ⟨⟨1, 1⟩, by dsimp only; rw [Algebra.smul_def]⟩
    · exact ⟨⟨-2, 1⟩, by
        dsimp only
        rw [Algebra.smul_def, ← map_mul, ← map_mul]
        congr 1⟩
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have : ι₅ 2 = ι₅ 2 * ι₅ ⟨1, 1⟩ -
        ι₅ ⟨1, 1⟩ * ι₅ ⟨1, 1⟩ -
        ι₅ 2 * ι₅ 2 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
      congr 1
    rw [this]
    exact sub_mem (sub_mem (mul_mem_mul h2 h1) (mul_mem_mul h1 h1)) (mul_mem_mul h2 h2)

/-- `(2, 1 + √-5)` is an invertible fractional ideal. -/
theorem isUnit_negFiveIdeal : IsUnit negFiveIdeal := by
  have h2 : IsUnit (span ZSqrtNegFive {ι₅ 2}) := by
    have hne : ι₅ 2 ≠ 0 := by
      rw [← map_zero (ι₅)]
      exact (IsFractionRing.injective ZSqrtNegFive ZSqrtNegFiveFrac).ne fun h => by
        simpa using congr_arg Zsqrtd.re h
    refine isUnit_iff_exists_inv.2 ⟨span ZSqrtNegFive {(ι₅ 2)⁻¹}, ?_⟩
    rw [span_mul_span, Set.singleton_mul_singleton, mul_inv_cancel₀ hne, ← one_eq_span]
  rw [← negFiveIdeal_mul_self] at h2
  exact isUnit_of_mul_isUnit_left h2

/-- `(2, 1 + √-5)` is not principal: it is not isomorphic to `ℤ[√-5]`. -/
theorem isEmpty_negFiveIdeal_linearEquiv :
    IsEmpty (negFiveIdeal ≃ₗ[ZSqrtNegFive] ZSqrtNegFive) := by
  refine ⟨fun e => ?_⟩
  set x : negFiveIdeal := e.symm 1
  have key (m : negFiveIdeal) : (m : ZSqrtNegFiveFrac) = e m • (x : ZSqrtNegFiveFrac) := by
    rw [← Submodule.coe_smul, ← LinearEquiv.map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  obtain ⟨a, b, hab⟩ := mem_span_pair.1 x.2
  set y : ZSqrtNegFive := a * 2 + b * ⟨1, 1⟩ with hy
  have hx : (x : ZSqrtNegFiveFrac) = ι₅ y := by
    rw [← hab, hy, map_add, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
  have inj := IsFractionRing.injective ZSqrtNegFive ZSqrtNegFiveFrac
  have e2 := key ⟨_, subset_span (by simp : ι₅ 2 ∈ _)⟩
  have e1 := key ⟨_, subset_span (by simp : ι₅ ⟨1, 1⟩ ∈ _)⟩
  rw [hx, Algebra.smul_def, ← map_mul] at e2 e1
  have n2 := congr_arg Zsqrtd.norm (inj e2)
  have n1 := congr_arg Zsqrtd.norm (inj e1)
  have hpar : y.re - y.im = 2 * (a.re - a.im - 3 * b.im) := by
    rw [hy]
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat,
      Zsqrtd.im_ofNat]
    ring
  clear_value y
  rw [Zsqrtd.norm_mul] at n2 n1
  have h4 : Zsqrtd.norm (2 : ZSqrtNegFive) = 4 := rfl
  have h6 : Zsqrtd.norm (⟨1, 1⟩ : ZSqrtNegFive) = 6 := rfl
  change Zsqrtd.norm (2 : ZSqrtNegFive) = _ at n2
  rw [h4] at n2
  change Zsqrtd.norm (⟨1, 1⟩ : ZSqrtNegFive) = _ at n1
  rw [h6] at n1
  have hNy := Zsqrtd.norm_nonneg (by norm_num) y
  have hd : y.norm ∣ 2 := by
    have d4 : y.norm ∣ 4 := Dvd.intro_left _ n2.symm
    have d6 : y.norm ∣ 6 := Dvd.intro_left _ n1.symm
    simpa using dvd_sub d6 d4
  have hpos : 0 < y.norm := by
    rcases hNy.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at n2
      norm_num at n2
  have hle : y.norm ≤ 2 := Int.le_of_dvd (by norm_num) hd
  rw [Zsqrtd.norm_def] at hpos hle
  have hv2 : y.im * y.im = 0 := by nlinarith [mul_self_nonneg y.re, mul_self_nonneg y.im]
  have hv : y.im = 0 := mul_self_eq_zero.1 hv2
  rw [hv, sub_zero] at hpar
  rw [hpar, hv] at hle hpos
  generalize a.re - a.im - 3 * b.im = t at hle hpos
  have ht : t * t = 0 := by nlinarith [mul_self_nonneg t]
  rw [mul_self_eq_zero.1 ht] at hpos
  norm_num at hpos

/-- `A_n = ℤ[√-5][x]/(x^{n+1})`, the `n`-th infinitesimal neighbourhood of `x = 0` in
`𝔸¹_{ℤ[√-5]}`. -/
abbrev negFiveTruncRing (n : ℕ) : CommRingCat.{0} :=
  CommRingCat.of (ZSqrtNegFive[X] ⧸ Ideal.span {(X : ZSqrtNegFive[X]) ^ (n + 1)})

/-- The closed embedding `Spec A_n → Spec A_{n+1}`. -/
def negFiveTruncMap (n : ℕ) : negFiveTruncRing (n + 1) ⟶ negFiveTruncRing n :=
  CommRingCat.ofHom <| Ideal.Quotient.factor <| Ideal.span_singleton_le_span_singleton.2 <|
    pow_dvd_pow X (Nat.le_succ _)

/-- The projection `Spec A_n → Spec ℤ[√-5]`, i.e. `ℤ[√-5] → A_n`. -/
def negFiveTruncUnit (n : ℕ) : CommRingCat.of ZSqrtNegFive ⟶ negFiveTruncRing n :=
  CommRingCat.ofHom ((Ideal.Quotient.mk _).comp C)

/-- The projections `ℤ[√-5] → A_n` are compatible with the transitions. -/
theorem negFiveTruncUnit_comp (n : ℕ) :
    negFiveTruncUnit (n + 1) ≫ negFiveTruncMap n = negFiveTruncUnit n :=
  rfl

/-- The invertible `ℤ[√-5]`-module `(2, 1 + √-5)`. -/
abbrev negFiveModule : ModuleCat.{0} (CommRingCat.of ZSqrtNegFive) :=
  ModuleCat.of (CommRingCat.of ZSqrtNegFive)
    ↥(isUnit_negFiveIdeal.unit : Submodule ZSqrtNegFive ZSqrtNegFiveFrac)

end AlgebraicGeometry.IndLineBundle.Prep

namespace Algebra.DiffOpRing.Prep

open Polynomial

/-- Removing the degree-`(i+1)` term of `p`, of degree `≤ i + 1`, leaves degree `≤ i`. -/
theorem sub_lead_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {i : ℕ} {p : A[X]}
    (hp : p ∈ (degreeLE A ((i + 1 : ℕ) : WithBot ℕ)).restrictScalars R) :
    p - C (p.coeff (i + 1)) * X ^ (i + 1) ∈ (degreeLE A (i : WithBot ℕ)).restrictScalars R := by
  rw [Submodule.restrictScalars_mem, mem_degreeLE] at hp ⊢
  rw [degree_le_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [coeff_sub, coeff_C_mul_X_pow]
  have hm' : i + 1 ≤ m := by exact_mod_cast hm
  rcases hm'.lt_or_eq with h | rfl
  · rw [if_neg h.ne', hp m (by exact_mod_cast h), sub_zero]
  · rw [if_pos rfl, sub_self]

end Algebra.DiffOpRing.Prep

namespace Algebra.AffineReflexiveGraph.Prep

/-- `𝔸¹_ℚ` is smooth over `ℚ`. -/
instance instSmoothRatPolynomial : Algebra.Smooth ℚ (Polynomial ℚ) := {}

end Algebra.AffineReflexiveGraph.Prep

namespace Algebra.TwistedDiffOp.Prep

open Polynomial

/-- The commutator with `x`, `c(P) = P ∘ x - x ∘ P`. -/
def commX : Module.End ℚ (Module.End ℚ ℚ[X]) :=
  LinearMap.mulRight ℚ (LinearMap.mulLeft ℚ X) - LinearMap.mulLeft ℚ (LinearMap.mulLeft ℚ X)

theorem commX_apply (P : Module.End ℚ ℚ[X]) :
    commX P = P * LinearMap.mulLeft ℚ X - LinearMap.mulLeft ℚ X * P := rfl

theorem commX_mul (P Q : Module.End ℚ ℚ[X]) : commX (P * Q) = P * commX Q + commX P * Q := by
  simp only [commX_apply, mul_sub, sub_mul, mul_assoc]; abel

theorem commX_pow_succ (n : ℕ) (P : Module.End ℚ ℚ[X]) :
    (commX ^ (n + 1)) P = (commX ^ n) (commX P) := by
  rw [pow_succ, Module.End.mul_apply]

theorem commX_pow_succ' (n : ℕ) (P : Module.End ℚ ℚ[X]) :
    (commX ^ (n + 1)) P = commX ((commX ^ n) P) := by
  rw [pow_succ', Module.End.mul_apply]

/-- An operator commuting with `x` is the multiplication by its value at `1`. -/
theorem eq_mulLeft_of_commX_eq_zero {P : Module.End ℚ ℚ[X]} (h : commX P = 0) :
    P = LinearMap.mulLeft ℚ (P 1) := by
  have hX (f : ℚ[X]) : P (X * f) = X * P f := by
    have := LinearMap.congr_fun h f
    simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      LinearMap.zero_apply, sub_eq_zero] at this
    exact this
  refine LinearMap.ext fun f => ?_
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hX, ih]; simp [mul_left_comm]

/-- Leibniz: `c^{m+n}(PQ) = (m+n choose m) cᵐP cⁿQ` when `c^{m+1} P = 0 = c^{n+1} Q`. -/
theorem commX_pow_mul (m : ℕ) : ∀ (n : ℕ) (P Q : Module.End ℚ ℚ[X]),
    (commX ^ (m + 1)) P = 0 → (commX ^ (n + 1)) Q = 0 →
    (commX ^ (m + n)) (P * Q) = ((m + n).choose m : ℚ) • ((commX ^ m) P * (commX ^ n) Q) := by
  induction m with
  | zero =>
    intro n
    induction n with
    | zero => intro P Q _ _; simp
    | succ n ih =>
      intro P Q hP hQ
      rw [zero_add, pow_one] at hP
      have ih' := ih P (commX Q) (by rw [zero_add, pow_one, hP]) (by rwa [← commX_pow_succ])
      simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero,
        Module.End.one_apply] at ih' ⊢
      rw [commX_pow_succ, commX_mul, hP, zero_mul, add_zero, ih', ← commX_pow_succ]
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro P Q hP hQ
      rw [zero_add, pow_one] at hQ
      have ih' := ihm 0 (commX P) Q (by rwa [← commX_pow_succ]) (by rw [zero_add, pow_one, hQ])
      simp only [add_zero, Nat.choose_self, Nat.cast_one, one_smul, pow_zero,
        Module.End.one_apply] at ih' ⊢
      rw [commX_pow_succ, commX_mul, hQ, mul_zero, zero_add, ih', ← commX_pow_succ]
    | succ n ihn =>
      intro P Q hP hQ
      have h1 := ihn P (commX Q) hP (by rwa [← commX_pow_succ])
      have h2 := ihm (n + 1) (commX P) Q (by rwa [← commX_pow_succ]) hQ
      rw [← commX_pow_succ] at h1
      rw [← commX_pow_succ, show m + (n + 1) = m + 1 + n by omega] at h2
      rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega, commX_pow_succ, commX_mul, map_add,
        h1, h2, ← add_smul]
      congr 1
      rw [show m + 1 + n + 1 = (m + 1 + n) + 1 by omega, show m + 1 + n = m + (n + 1) by omega,
        Nat.choose_succ_succ', Nat.cast_add, add_comm]

theorem commX_pow_mul_eq_zero {m n : ℕ} {P Q : Module.End ℚ ℚ[X]}
    (hP : (commX ^ (m + 1)) P = 0) (hQ : (commX ^ (n + 1)) Q = 0) :
    (commX ^ (m + n + 1)) (P * Q) = 0 := by
  rw [commX_pow_succ', commX_pow_mul m n P Q hP hQ, map_smul, commX_mul, ← commX_pow_succ',
    ← commX_pow_succ', hP, hQ, mul_zero, zero_mul, add_zero, smul_zero]

theorem commX_pow_eq_zero_mono {m n : ℕ} (h : m ≤ n) {P : Module.End ℚ ℚ[X]}
    (hP : (commX ^ m) P = 0) : (commX ^ n) P = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_apply, hP, map_zero]

theorem commX_mulLeft (a : ℚ[X]) : commX (LinearMap.mulLeft ℚ a) = 0 :=
  LinearMap.ext fun f => by simp [commX_apply, mul_left_comm]

/-- `D_{𝔸¹}`: the `ℚ`-linear operators on `ℚ[x]` killed by a power of `[·, x]`. -/
def weylOps : Subalgebra ℚ (Module.End ℚ ℚ[X]) where
  carrier := {P | ∃ n, (commX ^ n) P = 0}
  mul_mem' := by
    rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
    exact ⟨m + n + 1, commX_pow_mul_eq_zero (commX_pow_eq_zero_mono m.le_succ hP)
      (commX_pow_eq_zero_mono n.le_succ hQ)⟩
  add_mem' := by
    rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
    exact ⟨max m n, by rw [map_add, commX_pow_eq_zero_mono (le_max_left m n) hP,
      commX_pow_eq_zero_mono (le_max_right m n) hQ, add_zero]⟩
  algebraMap_mem' r := ⟨1, by
    rw [pow_one, commX_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, sub_self]⟩

/-- `O_X → D_X`, multiplication. -/
def weylι : ℚ[X] →ₐ[ℚ] weylOps :=
  (Algebra.lmul ℚ ℚ[X]).codRestrict weylOps fun a => ⟨1, by rw [pow_one]; exact commX_mulLeft a⟩

theorem weylι_coe (a : ℚ[X]) : (weylι a : Module.End ℚ ℚ[X]) = LinearMap.mulLeft ℚ a := rfl

/-- The order filtration: `Λ_n = {P | c^{n+1} P = 0}`. -/
def weylFil (n : ℕ) : AddSubgroup weylOps where
  carrier := {P | (commX ^ (n + 1)) (P : Module.End ℚ ℚ[X]) = 0}
  add_mem' {P Q} hP hQ := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, map_add] at hP hQ ⊢; rw [hP, hQ, add_zero]
  zero_mem' := by simp
  neg_mem' {P} hP := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_neg, map_neg] at hP ⊢; rw [hP, neg_zero]

/-- `d/dx` as a vector field on `𝔸¹`. -/
abbrev ddx : Derivation ℚ ℚ[X] ℚ[X] := derivative'

theorem derivation_eq_smul_ddx (ξ : Derivation ℚ ℚ[X] ℚ[X]) : ξ = ξ X • ddx :=
  derivation_ext (by simp)

/-- `Θ_{𝔸¹} ≅ O`, `ξ ↦ ξ(x)`. -/
def derivationEquiv : Derivation ℚ ℚ[X] ℚ[X] ≃ₗ[ℚ[X]] ℚ[X] where
  toFun ξ := ξ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := a • ddx
  left_inv ξ := (derivation_eq_smul_ddx ξ).symm
  right_inv a := by simp

/-- `Θ_{𝔸¹}` is free (of rank one). -/
instance instFreeDerivationRatPolynomial : Module.Free ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  .of_equiv derivationEquiv.symm

/-- `Θ_{𝔸¹}` is finite. -/
instance instFiniteDerivationRatPolynomial : Module.Finite ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  .equiv derivationEquiv.symm

/-- `Sym Θ_{𝔸¹} → O[T]`, `ξ ↦ ξ(x) T`. -/
def symEval : SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) →ₐ[ℚ[X]] ℚ[X][X] :=
  SymmetricAlgebra.lift ((LinearMap.toSpanSingleton ℚ[X] ℚ[X][X] X) ∘ₗ derivationEquiv.toLinearMap)

theorem symEval_smul_pow (a : ℚ[X]) (n : ℕ) :
    symEval (a • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n) = C a * X ^ n := by
  simp [symEval, derivationEquiv, smul_eq_C_mul]

theorem smul_pow_injective (n : ℕ) {a b : ℚ[X]}
    (h : a • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n = b • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n) :
    a = b := by
  have h' := congr_arg symEval h
  rw [symEval_smul_pow, symEval_smul_pow] at h'
  simpa using congr_arg (coeff · n) h'

/-- `cⁿP` is the multiplication by `(cⁿP)(1)` when `c^{n+1} P = 0`. -/
theorem commX_pow_eq_mulLeft {n : ℕ} {P : Module.End ℚ ℚ[X]} (h : (commX ^ (n + 1)) P = 0) :
    (commX ^ n) P = LinearMap.mulLeft ℚ ((commX ^ n) P 1) :=
  eq_mulLeft_of_commX_eq_zero (by rwa [← commX_pow_succ'])

/-- An operator of order `≤ 1`: `[P, a] = (cP)(1) · a'`. -/
theorem apply_mul_of_commX_commX {P : Module.End ℚ ℚ[X]} (hP : commX (commX P) = 0)
    (a f : ℚ[X]) : P (a * f) = a * P f + commX P 1 * derivative a * f := by
  have hX (f : ℚ[X]) : P (X * f) = X * P f + commX P 1 * f := by
    have := LinearMap.congr_fun (eq_mulLeft_of_commX_eq_zero hP) f
    simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.mulLeft_apply] at this
    have h1 : (commX P) 1 = P (X * 1) - X * P 1 := by
      simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply]
    rw [h1, ← this]; ring
  induction a using Polynomial.induction_on generalizing f with
  | C r => simp [← smul_eq_C_mul]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, derivative_add]; ring
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, mul_assoc, ih, hX]
    simp only [derivative_mul, derivative_X, derivative_C, derivative_X_pow]
    ring

/-- `c(∂^{j+1}) = (j+1) ∂^j`. -/
theorem commX_derivative_pow (j : ℕ) :
    commX ((derivative : Module.End ℚ ℚ[X]) ^ (j + 1)) = ((j + 1 : ℕ) : ℚ) • derivative ^ j := by
  refine LinearMap.ext fun f => ?_
  simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    Module.End.pow_apply, LinearMap.smul_apply]
  rw [mul_comm X f, iterate_derivative_mul_X, mul_comm, add_sub_cancel_left, Nat.add_sub_cancel,
    Nat.cast_smul_eq_nsmul]

theorem commX_mulLeft_mul (a : ℚ[X]) (Q : Module.End ℚ ℚ[X]) :
    commX (LinearMap.mulLeft ℚ a * Q) = LinearMap.mulLeft ℚ a * commX Q := by
  rw [commX_mul, commX_mulLeft, zero_mul, add_zero]

/-- `cⁿ(a ∂ⁿ) = n! a`. -/
theorem commX_pow_mulLeft_derivative_pow (a : ℚ[X]) (n : ℕ) :
    (commX ^ n) (LinearMap.mulLeft ℚ a * derivative ^ n) =
      (n.factorial : ℚ) • LinearMap.mulLeft ℚ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [commX_pow_succ, commX_mulLeft_mul, commX_derivative_pow, mul_smul_comm, map_smul, ih,
      smul_smul, Nat.factorial_succ, Nat.cast_mul]

/-- The coefficient `(cⁿP)(1)/n!` of `∂ⁿ`. -/
def leadCoeff (n : ℕ) : Module.End ℚ ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (n.factorial : ℚ)⁻¹ • (LinearMap.applyₗ (1 : ℚ[X])) ∘ₗ commX ^ n

theorem leadCoeff_apply (n : ℕ) (P : Module.End ℚ ℚ[X]) :
    leadCoeff n P = (n.factorial : ℚ)⁻¹ • (commX ^ n) P 1 := rfl

theorem leadCoeff_eq_zero_iff {n : ℕ} {P : Module.End ℚ ℚ[X]} (h : (commX ^ (n + 1)) P = 0) :
    leadCoeff n P = 0 ↔ (commX ^ n) P = 0 := by
  rw [leadCoeff_apply, smul_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
  simp only [Nat.factorial_ne_zero, false_or]
  exact ⟨fun h0 => by rw [commX_pow_eq_mulLeft h, h0, LinearMap.mulLeft_zero_eq_zero],
    fun h0 => by rw [h0, LinearMap.zero_apply]⟩

theorem leadCoeff_mul {m n : ℕ} {P Q : Module.End ℚ ℚ[X]} (hP : (commX ^ (m + 1)) P = 0)
    (hQ : (commX ^ (n + 1)) Q = 0) :
    leadCoeff (m + n) (P * Q) = leadCoeff m P * leadCoeff n Q := by
  have key := LinearMap.congr_fun (commX_pow_eq_mulLeft hP) ((commX ^ n) Q 1)
  rw [LinearMap.mulLeft_apply] at key
  simp only [leadCoeff_apply, commX_pow_mul m n P Q hP hQ, LinearMap.smul_apply,
    Module.End.mul_apply, key, smul_smul, smul_mul_smul_comm]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial m n
  rw [← Nat.choose_symm_add] at h
  have h' : ((m + n).factorial : ℚ) = (m + n).choose m * m.factorial * n.factorial := by
    exact_mod_cast h.symm
  have hc : ((m + n).choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [h']
  field_simp

theorem range_ι_pow (n : ℕ) (s : SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) :
    s ∈ LinearMap.range (SymmetricAlgebra.ι ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) ^ n ↔
      ∃ a : ℚ[X], a • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n = s := by
  have hr : LinearMap.range (SymmetricAlgebra.ι ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) =
      Submodule.span ℚ[X] {SymmetricAlgebra.ι ℚ[X] _ ddx} := by
    ext t
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨ξ, rfl⟩
      exact ⟨ξ X, by rw [← map_smul, ← derivation_eq_smul_ddx]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a • ddx, map_smul _ _ _⟩
  rw [hr, Submodule.span_pow, Set.singleton_pow, Submodule.mem_span_singleton]

/-- The principal symbol `σ_n(P) = (cⁿP)(1)/n! · ∂ⁿ ∈ Sym^n Θ_{𝔸¹}`. -/
def weylSymbol (n : ℕ) : weylFil n →+ SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  AddMonoidHom.mk' (fun P => leadCoeff n (P : weylOps) • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n)
    fun P Q => by simp only [AddSubgroup.coe_add, Subalgebra.coe_add, map_add, add_smul]

end Algebra.TwistedDiffOp.Prep

namespace AlgebraicGeometry.IndLineBundle

open Prep

/-- The line bundle on `X = colim Spec A_n` pulled back from `Spec R` along compatible maps
`g_n : R → A_n` (`g_{n+1} ≫ f_n = g_n`): `L_n = A_n ⊗_R M`, with the canonical base-change
isomorphisms `A_n ⊗_{A_{n+1}} (A_{n+1} ⊗_R M) ≅ A_n ⊗_R M`.
Catalogue: rt-def-line-bundle. -/
def baseChange {A : ℕ → CommRingCat.{u}} (f : ∀ n, A (n + 1) ⟶ A n)
    {R : CommRingCat.{u}} (g : ∀ n, R ⟶ A n) (hg : ∀ n, g (n + 1) ≫ f n = g n)
    (M : ModuleCat.{u} R) [Module.Invertible R M] : IndLineBundle A f where
  L n := (ModuleCat.extendScalars (g n).hom).obj M
  invertible n := by
    let := (g n).hom.toAlgebra
    exact (inferInstance : Module.Invertible (A n) (TensorProduct R (A n) M))
  transition n := ((ModuleCat.extendScalarsComp (g (n + 1)).hom (f n).hom).app M).symm ≪≫
    eqToIso (by rw [← CommRingCat.hom_comp, hg])

/-- The line bundle of the non-principal invertible ideal `(2, 1 + √-5)` on the ind-scheme
`colim Spec ℤ[√-5][x]/(x^{n+1})` (non-injective transitions): `L_n = A_n ⊗ (2, 1 + √-5)`, with
the canonical base-change transitions. No `L_n` is isomorphic to `O`
(`isEmpty_negFive_prepWitness_iso`).
Catalogue: rt-def-line-bundle. -/
def negFive_prepWitness : IndLineBundle negFiveTruncRing negFiveTruncMap :=
  baseChange negFiveTruncMap negFiveTruncUnit negFiveTruncUnit_comp negFiveModule

/-- Non-degeneracy: no `L_n` of `negFive_prepWitness` is isomorphic to `O = A_n`
(base change along `x ↦ 0` would make `(2, 1 + √-5)` principal).
Catalogue: rt-def-line-bundle. -/
theorem isEmpty_negFive_prepWitness_iso (n : ℕ) :
    IsEmpty (negFive_prepWitness.L n ≅
      ModuleCat.of (negFiveTruncRing n) (negFiveTruncRing n)) := by
  refine ⟨fun i => ?_⟩
  let ev : negFiveTruncRing n ⟶ CommRingCat.of ZSqrtNegFive :=
    CommRingCat.ofHom <| Ideal.Quotient.lift _ Polynomial.constantCoeff fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp
  have hev : ev.hom.comp (negFiveTruncUnit n).hom = RingHom.id _ :=
    RingHom.ext fun a => by simp [ev, negFiveTruncUnit]
  let F := ModuleCat.extendScalars ev.hom
  let e1 : F.obj (negFive_prepWitness.L n) ≅ negFiveModule :=
    ((ModuleCat.extendScalarsComp (negFiveTruncUnit n).hom ev.hom).app _).symm ≪≫
      eqToIso (by rw [hev]) ≪≫ (ModuleCat.extendScalarsId _).app _
  let e2 : F.obj (ModuleCat.of (negFiveTruncRing n) (negFiveTruncRing n)) ≅
      ModuleCat.of (CommRingCat.of ZSqrtNegFive) (CommRingCat.of ZSqrtNegFive) :=
    (Functor.Monoidal.εIso F).symm
  exact isEmpty_negFiveIdeal_linearEquiv.false (e1.symm ≪≫ F.mapIso i ≪≫ e2).toLinearEquiv

end AlgebraicGeometry.IndLineBundle

namespace Algebra.DiffOpRing

open Polynomial Prep

/-- `Sym_A Θ_X = A[ξ]` with the degree filtration, for `Θ_X = A ∂` free of rank one: a ring of
differential operators in Simpson's sense, commutative (`Λ^{Dol}`).
Catalogue: rt-def-sheaf-rings-differential-operators. -/
def symDiffOpRing (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    DiffOpRing R A A[X] where
  ι := (Algebra.ofId A A[X]).restrictScalars R
  F i := (degreeLE A (i : WithBot ℕ)).restrictScalars R
  mono _ _ h := degreeLE_mono (WithBot.coe_le_coe.2 h)
  mul_le i j := Submodule.mul_le.2 fun p hp q hq => by
    simp only [Submodule.restrictScalars_mem, mem_degreeLE] at hp hq ⊢
    exact (degree_mul_le p q).trans (by push_cast; exact add_le_add hp hq)
  exhaustive p := ⟨p.natDegree, mem_degreeLE.2 degree_le_natDegree⟩
  zero_eq := by
    ext p
    simp only [Submodule.restrictScalars_mem, mem_degreeLE, LinearMap.mem_range,
      AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', Algebra.ofId_apply,
      Polynomial.algebraMap_eq, Nat.cast_zero]
    exact ⟨fun h => ⟨_, (eq_C_of_degree_le_zero h).symm⟩, fun ⟨a, ha⟩ => ha ▸ degree_C_le⟩
  commutator_mem i a x _ := by rw [mul_comm, sub_self]; exact zero_mem _
  fg_gr i := by
    refine ⟨{X ^ (i + 1)}, ?_, fun p hp => ?_⟩
    · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      exact mem_degreeLE.2 ((degree_X_pow_le (R := A) (i + 1)).trans le_rfl)
    · have h1 : C (p.coeff (i + 1)) * X ^ (i + 1) ∈ Submodule.span R {y | ∃ a, ∃ x ∈
          ({X ^ (i + 1)} : Finset A[X]), y = (Algebra.ofId A A[X]).restrictScalars R a * x} :=
        Submodule.subset_span ⟨p.coeff (i + 1), X ^ (i + 1), Finset.mem_singleton_self _, by simp⟩
      simpa using Submodule.add_mem_sup h1 (sub_lead_mem hp)
  gen i p hp := by
    have h1 : X * (C (p.coeff (i + 1)) * X ^ i) ∈
        (degreeLE A ((1 : ℕ) : WithBot ℕ)).restrictScalars R *
          (degreeLE A (i : WithBot ℕ)).restrictScalars R :=
      Submodule.mul_mem_mul (mem_degreeLE.2 (by simpa using degree_X_le))
        (mem_degreeLE.2 ((degree_C_mul_X_pow_le _ _).trans le_rfl))
    have h2 : X * (C (p.coeff (i + 1)) * X ^ i) = C (p.coeff (i + 1)) * X ^ (i + 1) := by ring
    rw [h2] at h1
    simpa using Submodule.add_mem_sup h1 (sub_lead_mem hp)

/-- Simpson's `Λ^{Dol} = Sym Θ_X = ℚ[x][ξ]` on the affine line `X = 𝔸¹_ℚ` over `S = Spec ℚ`,
filtered by degree in `ξ`: `Λ ≠ O_X` and the filtration does not stop (`ξ ∈ Λ_1 \ Λ_0`).
Catalogue: rt-def-sheaf-rings-differential-operators. -/
def affineLineSymDiffOpRing_prepWitness : DiffOpRing ℚ ℚ[X] ℚ[X][X] :=
  symDiffOpRing ℚ ℚ[X]

end Algebra.DiffOpRing

namespace Algebra.TwistedDiffOp

open Polynomial Prep

/-- The ring `D_X` of differential operators on `X = 𝔸¹_ℚ` as a tdo (the untwisted case
`Λ = D_X` of BD §7.11.11): order filtration, `Gr D_X ≅ Sym Θ_X` by the principal symbol, and the
anchor `[P, a] = σ_1(P)(a)`. Non-commutative: `[∂, x] = 1`.
Catalogue: rt-def-twisted-differential-operators. -/
def weylTwistedDiffOp_prepWitness : TwistedDiffOp ℚ ℚ[X] weylOps where
  ι := weylι
  F := weylFil
  mono m n h P hP := commX_pow_eq_zero_mono (Nat.succ_le_succ h) hP
  mul_mem {m n} P Q hP hQ := by
    change (commX ^ (m + n + 1)) ((P : Module.End ℚ ℚ[X]) * Q) = 0
    exact commX_pow_mul_eq_zero hP hQ
  exhaustive P := by
    obtain ⟨n, hn⟩ := P.2
    exact ⟨n, commX_pow_eq_zero_mono n.le_succ hn⟩
  mem_zero_iff P := by
    change (commX ^ (0 + 1)) (P : Module.End ℚ ℚ[X]) = 0 ↔ _
    rw [zero_add, pow_one]
    refine ⟨fun h => ⟨(P : Module.End ℚ ℚ[X]) 1, Subtype.ext ?_⟩, ?_⟩
    · exact (eq_mulLeft_of_commX_eq_zero h).symm
    · rintro ⟨a, rfl⟩
      rw [weylι_coe, commX_mulLeft]
  symbol := weylSymbol
  symbol_ι a := by
    simp [weylSymbol, leadCoeff_apply, weylι_coe, Algebra.algebraMap_eq_smul_one]
  symbol_mul {m n} P Q := by
    simp only [weylSymbol, AddMonoidHom.mk'_apply, Subalgebra.coe_mul]
    rw [leadCoeff_mul P.2 Q.2, pow_add, smul_mul_smul_comm]
  symbol_eq_zero_iff n P := by
    have hP : (commX ^ (n + 1)) (P : Module.End ℚ ℚ[X]) = 0 := P.2
    simp only [weylSymbol, AddMonoidHom.mk'_apply]
    rw [show (0 : SymmetricAlgebra ℚ[X] _) = (0 : ℚ[X]) • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n by
      rw [zero_smul]]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 := (leadCoeff_eq_zero_iff hP).1 (smul_pow_injective n h)
      rcases n with _ | m
      · left; exact Subtype.ext (by simpa using h0)
      · exact Or.inr ⟨m, m.lt_succ_self, h0⟩
    · congr 1
      refine (leadCoeff_eq_zero_iff hP).2 ?_
      rcases h with h | ⟨m, hm, h⟩
      · rw [h, ZeroMemClass.coe_zero, map_zero]
      · exact commX_pow_eq_zero_mono hm h
  mem_pow_iff n s := by
    rw [range_ι_pow]
    constructor
    · rintro ⟨a, rfl⟩
      have h1 : (commX ^ (n + 1)) (LinearMap.mulLeft ℚ a * derivative ^ n) = 0 := by
        rw [commX_pow_succ', commX_pow_mulLeft_derivative_pow, map_smul, commX_mulLeft,
          smul_zero]
      refine ⟨⟨⟨LinearMap.mulLeft ℚ a * derivative ^ n, n + 1, h1⟩, h1⟩, ?_⟩
      simp only [weylSymbol, AddMonoidHom.mk'_apply]
      congr 1
      rw [leadCoeff_apply, commX_pow_mulLeft_derivative_pow, LinearMap.smul_apply, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul,
        LinearMap.mulLeft_apply, mul_one]
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
  commutator_ι x ξ a hx := by
    have hx2 : commX (commX (x : Module.End ℚ ℚ[X])) = 0 := by
      have h : (commX ^ (1 + 1)) (x : Module.End ℚ ℚ[X]) = 0 := x.2
      rwa [commX_pow_succ', pow_one] at h
    have hξ : leadCoeff 1 (x : Module.End ℚ ℚ[X]) = ξ X := by
      refine smul_pow_injective 1 ?_
      simp only [weylSymbol, AddMonoidHom.mk'_apply] at hx
      rw [hx, pow_one, ← map_smul, ← derivation_eq_smul_ddx]
    rw [leadCoeff_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at hξ
    refine Subtype.ext (LinearMap.ext fun f => ?_)
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, weylι_coe, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.mulLeft_apply]
    rw [apply_mul_of_commX_commX hx2, hξ, derivation_eq_smul_ddx ξ]
    simp only [Derivation.smul_apply, smul_eq_mul, derivative'_apply, derivative_X, mul_one]
    ring

end Algebra.TwistedDiffOp

namespace Algebra.AffineReflexiveGraph

open Polynomial Prep

/-- The pair groupoid `𝔸¹ × 𝔸¹ ⇉ 𝔸¹` over `ℚ`, presenting `Y = Spec ℚ`: `s ≠ t`, and every vector
field on `𝔸¹` is tangent to the fibres of `U → Y` (`mem_relTangent_pair`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def linePair_prepWitness : AffineReflexiveGraph ℚ ℚ[X] (TensorProduct ℚ ℚ[X] ℚ[X]) :=
  pair ℚ ℚ[X]

/-- `∂/∂x₁` along the diagonal of `𝔸¹ × 𝔸¹ ⇉ 𝔸¹`, vertical for `src`: the `src`-vertical
tangent field along the unit whose `ξ_δ = δ ∘ t^*` is `d/dx`
(`vertical_prepWitness_comp_t`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def vertical_prepWitness : VerticalDerivation linePair_prepWitness :=
  Classical.choose (mem_relTangent_pair ℚ ℚ[X] (derivative' (R := ℚ)))

/-- Non-degeneracy: `ξ_δ = δ ∘ t^*` is the vector field `d/dx` on `𝔸¹` (not zero).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem vertical_prepWitness_comp_t :
    vertical_prepWitness.toLinearMap ∘ₗ linePair_prepWitness.t.toLinearMap =
      ((derivative' (R := ℚ) : Derivation ℚ ℚ[X] ℚ[X]) : Module.End ℚ ℚ[X]) :=
  (Classical.choose_spec (mem_relTangent_pair ℚ ℚ[X] (derivative' (R := ℚ)))).symm

/-- The arrow `Θ_{U/Y} → Θ_U` sends `δ` to `ξ_δ = δ ∘ t`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem anchor_apply {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (G : AffineReflexiveGraph k A B) (δ : G.VerticalDerivation) :
    ((G.anchor δ : Derivation k A A) : Module.End k A) = δ.toLinearMap ∘ₗ G.t.toLinearMap :=
  rfl

/-- The `A`-module structure of `Θ_{U/Y}` is pointwise: `(a • δ)(b) = a · δ(b)`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem smul_toLinearMap_apply {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (G : AffineReflexiveGraph k A B) (a : A)
    (δ : G.VerticalDerivation) (b : B) : (a • δ).toLinearMap b = a * δ.toLinearMap b :=
  rfl

/-- `relTangent` is the image of `Θ_{U/Y} → Θ_U`: the range of the `A`-linear `anchor`, so every
element is a derivation and the set is an `A`-submodule of `Θ_U`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem relTangent_eq_range {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (G : AffineReflexiveGraph k A B) :
    G.relTangent =
      Set.range fun δ : G.VerticalDerivation => ((G.anchor δ : Derivation k A A) : Module.End k A) :=
  Set.ext fun _ => ⟨fun ⟨δ, h⟩ => ⟨δ, h.symm⟩, fun ⟨δ, h⟩ => ⟨δ, h.symm⟩⟩

/-- For `Y = Spec ℚ` (the pair groupoid `𝔸¹ × 𝔸¹ ⇉ 𝔸¹`) the arrow `Θ_{U/Y} → Θ_U` is not zero:
some `ξ_δ` is `d/dx`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem exists_anchor_ne_zero_pair :
    ∃ (G : AffineReflexiveGraph ℚ ℚ[X] (TensorProduct ℚ ℚ[X] ℚ[X])) (δ : G.VerticalDerivation),
      G.anchor δ ≠ 0 := by
  refine ⟨linePair_prepWitness, vertical_prepWitness, fun h => ?_⟩
  have h1 : linePair_prepWitness.anchor vertical_prepWitness X =
      (derivative' (R := ℚ) : Derivation ℚ ℚ[X] ℚ[X]) X :=
    LinearMap.congr_fun vertical_prepWitness_comp_t X
  rw [h] at h1
  simp only [Derivation.zero_apply, derivative'_apply, derivative_X] at h1
  exact zero_ne_one h1

/-- For `Y = B𝔾_a` over `ℚ` (`U = Spec ℚ`, `R = 𝔾_a = Spec ℚ[X]`, `s = t` the structure map,
unit `X ↦ 0`): the vertical derivation `δ(p) = p'(0)` has `δ(X) = 1`, and `ξ_δ = 0`. So the arrow
`Θ_{U/Y} → Θ_U` has a nonzero kernel: `Θ_{U/Y}` (rank one) is not its image `relTangent = {0}`.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
theorem exists_anchor_eq_zero_bGa :
    ∃ G : AffineReflexiveGraph ℚ ℚ ℚ[X], G.s = Algebra.ofId ℚ ℚ[X] ∧
      G.t = Algebra.ofId ℚ ℚ[X] ∧ G.e = Polynomial.aeval 0 ∧
      ∃ δ : G.VerticalDerivation, δ.toLinearMap X = 1 ∧ G.anchor δ = 0 := by
  refine ⟨⟨Algebra.ofId ℚ ℚ[X], Algebra.ofId ℚ ℚ[X], Polynomial.aeval 0,
    fun a => by simp only [Algebra.ofId_apply, Polynomial.algebraMap_eq, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply],
    fun a => by simp only [Algebra.ofId_apply, Polynomial.algebraMap_eq, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply],
    RingHom.smooth_algebraMap.2 inferInstance⟩, rfl, rfl, rfl,
    ⟨{ toFun := fun p => (derivative p).eval 0
       map_add' := fun p q => by simp only [derivative_add, eval_add]
       map_smul' := fun c p => by
        simp only [derivative_smul, eval_smul, smul_eq_mul, RingHom.id_apply] },
      fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, derivative_mul, eval_add, eval_mul,
          coe_aeval_eq_eval]
        ring,
      fun a => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.ofId_apply, Polynomial.algebraMap_eq,
          derivative_C, eval_zero]⟩, ?_, ?_⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, derivative_X, eval_one]
  · refine Derivation.ext fun a => ?_
    simp only [← Derivation.coeFn_coe, anchor_apply, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, Algebra.ofId_apply, Polynomial.algebraMap_eq, LinearMap.coe_mk,
      AddHom.coe_mk, derivative_C, eval_zero]
    exact (Derivation.zero_apply a).symm

end Algebra.AffineReflexiveGraph

