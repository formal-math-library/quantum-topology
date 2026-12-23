import Canon.AlgebraicGeometry.DModule.ClosedImmersion
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

noncomputable section

open CategoryTheory

universe u v w

namespace Algebra
variable (k : Type u) {A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- Grothendieck's `Γ_[Y](M) = colim_k Hom_{O_X}(O_X/J^k, M)`, `Y = V(J)`: the elements of the left
`D_X`-module `M` killed by a power of `J`, a `D_X`-submodule. `Y = ∅` gives `0`, `J = 0` all `M`.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.2, unnumbered.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
def algebraicLocalSections (J : Ideal A) (M : Type v) [AddCommGroup M] [Module (diffOp k A) M] :
    Submodule (diffOp k A) M where
  carrier := {m | ∃ N : ℕ, ∀ a ∈ J ^ N, orderZeroMulDiffOp k A a • m = 0}
  add_mem' := by
    rintro m m' ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨max N N', fun a ha => by
      rw [smul_add, hN a (Ideal.pow_le_pow_right (le_max_left N N') ha),
        hN' a (Ideal.pow_le_pow_right (le_max_right N N') ha), add_zero]⟩
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  smul_mem' := by
    rintro c m ⟨N, hN⟩
    have key : ∀ (N n : ℕ) (P : diffOp k A), P.1 ∈ diffOpOrderLT (AlgHom.id k A) (n + 1) →
        ∀ m : M, (∀ a ∈ J ^ N, orderZeroMulDiffOp k A a • m = 0) →
          ∀ a ∈ J ^ (N + n), orderZeroMulDiffOp k A a • P • m = 0 := by
      intro N; induction N with
      | zero =>
        intro n P _ m hm a _
        have h1 : m = 0 := by
          simpa only [map_one, one_smul] using
            hm 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
        rw [h1, smul_zero, smul_zero]
      | succ N ihN =>
        have step : ∀ (n : ℕ) (P : diffOp k A) (m : M),
            P.1 ∈ diffOpOrderLT (AlgHom.id k A) (n + 1) →
            (∀ a ∈ J ^ (N + 1), orderZeroMulDiffOp k A a • m = 0) →
            (∀ c ∈ J ^ (N + n), ∀ j ∈ J, orderZeroMulDiffOp k A c •
              (P * orderZeroMulDiffOp k A j - orderZeroMulDiffOp k A j * P) • m = 0) →
            ∀ a ∈ J ^ (N + 1 + n), orderZeroMulDiffOp k A a • P • m = 0 := by
          intro n P m hP hm hC a ha
          rw [show N + 1 + n = N + n + 1 by omega, pow_succ'] at ha
          refine Submodule.mul_induction_on
            (C := fun a => orderZeroMulDiffOp k A a • P • m = 0) ha
            (fun j hj c hc => ?_) (fun x y hx hy => ?_)
          · have hjm : ∀ a ∈ J ^ N,
                orderZeroMulDiffOp k A a • orderZeroMulDiffOp k A j • m = 0 := fun a ha => by
              rw [← mul_smul, ← map_mul]; exact hm _ (pow_succ J N ▸ Ideal.mul_mem_mul ha hj)
            have hcomm : orderZeroMulDiffOp k A j • P • m =
                P • orderZeroMulDiffOp k A j • m -
                  (P * orderZeroMulDiffOp k A j - orderZeroMulDiffOp k A j * P) • m := by
              rw [show ∀ Q Q' : diffOp k A, (Q - Q') • m = Q • m - Q' • m from
                fun Q Q' => sub_smul Q Q' m, mul_smul, mul_smul, sub_sub_cancel]
            change orderZeroMulDiffOp k A (j * c) • P • m = 0
            rw [mul_comm, map_mul, mul_smul, hcomm, smul_sub, ihN n P hP _ hjm c hc,
              hC c hc j hj, sub_zero]
          · rw [map_add, add_smul, hx, hy, add_zero]
        intro n; induction n with
        | zero =>
          refine fun P hP m hm => step 0 P m hP hm fun c _ j _ => ?_
          rw [show P * orderZeroMulDiffOp k A j - orderZeroMulDiffOp k A j * P = 0 from
            Subtype.ext ((Submodule.mem_bot _).1 ((mem_diffOpOrderLT_succ _ _ _).1 hP j)),
            zero_smul, smul_zero]
        | succ n ihn =>
          refine fun P hP m hm => step (n + 1) P m hP hm fun c hc j _ => ?_
          exact ihn (P * orderZeroMulDiffOp k A j - orderZeroMulDiffOp k A j * P)
            ((mem_diffOpOrderLT_succ _ _ _).1 hP j) m hm c
            (by rwa [show N + 1 + n = N + (n + 1) by omega])
    have hc : ∃ h : c.1 ∈ diffOp k A, ∃ N' : ℕ,
        ∀ a ∈ J ^ N', orderZeroMulDiffOp k A a • (⟨c.1, h⟩ : diffOp k A) • m = 0 := by
      refine Submodule.iSup_induction _ (motive := fun Q => ∃ h : Q ∈ diffOp k A, ∃ N' : ℕ,
          ∀ a ∈ J ^ N', orderZeroMulDiffOp k A a • (⟨Q, h⟩ : diffOp k A) • m = 0)
        (show c.1 ∈ ⨆ n, diffOpOrderLT (AlgHom.id k A) n from c.2) (fun n Q hQ => ?_)
        ⟨zero_mem _, 0, fun a _ => ?_⟩ fun Q Q' ⟨h, N₁, h₁⟩ ⟨h', N₂, h₂⟩ =>
          ⟨add_mem h h', max N₁ N₂, fun a ha => ?_⟩
      · obtain _ | n := n
        · obtain rfl := (Submodule.mem_bot _).1 hQ
          exact ⟨zero_mem _, 0, fun a _ => by rw [show (⟨0, _⟩ : diffOp k A) = 0 from rfl,
            zero_smul, smul_zero]⟩
        · exact ⟨by exact Submodule.mem_iSup_of_mem (n + 1) hQ, N + n,
            key N n ⟨Q, _⟩ hQ m hN⟩
      · rw [show (⟨0, zero_mem _⟩ : diffOp k A) = 0 from rfl, zero_smul, smul_zero]
      · rw [show (⟨Q + Q', add_mem h h'⟩ : diffOp k A) = ⟨Q, h⟩ + ⟨Q', h'⟩ from rfl,
          add_smul, smul_add, h₁ a (Ideal.pow_le_pow_right (le_max_left _ _) ha),
          h₂ a (Ideal.pow_le_pow_right (le_max_right _ _) ha), add_zero]
    obtain ⟨_, N', hN'⟩ := hc
    exact ⟨N', hN'⟩

/-- The functor `Γ_[Y]` on left `D_X`-modules, a morphism restricted to the `J`-power torsion.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.2, unnumbered.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
def algebraicLocalSectionsFunctor (J : Ideal A) :
    ModuleCat.{u} (diffOp k A) ⥤ ModuleCat.{u} (diffOp k A) where
  obj M := ModuleCat.of _ (algebraicLocalSections k J M)
  map f := ModuleCat.ofHom <| f.hom.restrict fun m hm => by
    obtain ⟨N, hN⟩ := hm
    exact ⟨N, fun a ha => by rw [← map_smul, hN a ha, map_zero]⟩

/-- `Γ_[Y]` is additive.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.2, unnumbered.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
instance (J : Ideal A) : (algebraicLocalSectionsFunctor k J).Additive where
  map_add := by intros; ext; rfl

/-- Algebraic local cohomology `RΓ_[Y] : D⁺(D_X) ⥤ D⁺(D_X)`, the right derived functor of
`Γ_[Y]` (Mathlib's `Functor.rightDerivedFunctorPlus`, computed by injective resolutions).
See more: Mebkhout, *Une autre équivalence de catégories*, §1.2, unnumbered.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
def algebraicLocalCohomology (J : Ideal A) [HasDerivedCategory (ModuleCat.{u} (diffOp k A))] :
    DerivedCategory.Plus (ModuleCat.{u} (diffOp k A)) ⥤
      DerivedCategory.Plus (ModuleCat.{u} (diffOp k A)) :=
  (algebraicLocalSectionsFunctor k J).rightDerivedFunctorPlus

end Algebra

namespace WeylAlgebra
variable (R : Type u) [CommRing R] (ι : Type v)

/-- `D_Y → D_X`, `X_i ↦ X_{some i}`, `∂_i ↦ ∂_{some i}`, for `X = R^{Option ι}` and the
hyperplane `Y = {x_n = 0}`, `x_n = X none`: `D_Y` acts on a `D_X`-module through the variables
of `Y`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §12, unnumbered (after Lemma 12.1).
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
def hyperplaneInclusion : WeylAlgebra R ι →ₐ[R] WeylAlgebra R (Option ι) :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim (fun i => X (some i)) fun i => D (some i)), by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    · simpa only [map_mul, X] using RingQuot.mkAlgHom_rel R (Rel.XX (R := R) (some i) (some j))
    · simpa only [map_mul, D] using RingQuot.mkAlgHom_rel R (Rel.DD (R := R) (some i) (some j))
    · simpa only [map_mul, X, D] using
        RingQuot.mkAlgHom_rel R
          (Rel.DX (R := R) (some i) (some j) ((Option.some_injective ι).ne h))
    · simpa only [map_mul, map_add, map_one, X, D] using
        RingQuot.mkAlgHom_rel R (Rel.DXSelf (R := R) (some i))⟩

variable {R ι}

/-- Multiplication by `x_n = X none` on a left `D_X`-module `M`, `D_Y`-linear through
`hyperplaneInclusion` (`x_n` commutes with `X_{some i}` and `∂_{some i}`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §12, unnumbered (after Lemma 12.1).
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
def normalCoordMul (M : ModuleCat.{w} (WeylAlgebra R (Option ι))) :
    (ModuleCat.restrictScalars (hyperplaneInclusion R ι).toRingHom).obj M →ₗ[WeylAlgebra R ι]
      (ModuleCat.restrictScalars (hyperplaneInclusion R ι).toRingHom).obj M :=
    { toFun := fun m => (X none : WeylAlgebra R (Option ι)) • (show M from m)
      map_add' := fun m m' => smul_add _ (show M from m) m'
      map_smul' := fun P m => by
        have hc : X none * hyperplaneInclusion R ι P = hyperplaneInclusion R ι P * X none := by
          obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R ι) P
          induction x using FreeAlgebra.induction with
          | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes r _).symm
          | grade1 x =>
            rcases x with i | i <;>
              simp only [hyperplaneInclusion, RingQuot.liftAlgHom_mkAlgHom_apply,
                FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
            · simpa only [map_mul, X] using RingQuot.mkAlgHom_rel R (Rel.XX (R := R) none (some i))
            · simpa only [map_mul, X, D] using (RingQuot.mkAlgHom_rel R
                (Rel.DX (R := R) (some i) none (Option.some_ne_none i))).symm
          | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
          | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
        change (X none : WeylAlgebra R (Option ι)) •
            hyperplaneInclusion R ι P • (show M from m) =
          hyperplaneInclusion R ι P • (X none : WeylAlgebra R (Option ι)) • (show M from m)
        rw [← mul_smul, ← mul_smul, hc] }

/-- `M₀ = ker(x_n : M → M)` as a `D_Y`-module; `M₀ ⊆ Γ_[Y](M)`, `M₀ = L_{-1} i^+(M)`,
`i : Y → X`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §12, unnumbered (after Lemma 12.1).
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
def normalKer (M : ModuleCat.{w} (WeylAlgebra R (Option ι))) :
    ModuleCat.{w} (WeylAlgebra R ι) :=
  ModuleCat.of _ (LinearMap.ker (normalCoordMul M))

/-- `M₁ = coker(x_n : M → M) = M / x_n M` as a `D_Y`-module; `M₁ = i^+(M)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §12, unnumbered (after Lemma 12.1).
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
def normalCoker (M : ModuleCat.{w} (WeylAlgebra R (Option ι))) :
    ModuleCat.{w} (WeylAlgebra R ι) :=
  ModuleCat.of _ ((ModuleCat.restrictScalars (hyperplaneInclusion R ι).toRingHom).obj M ⧸
    LinearMap.range (normalCoordMul M))

end WeylAlgebra
