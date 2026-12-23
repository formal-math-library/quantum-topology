import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Field.ZMod

noncomputable section

open CategoryTheory MonoidalCategory DirectSum TensorProduct

namespace SuperFiberWidening

section Even

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The purely even `ZMod 2`-grading on a `k`-module: `V₀ = V`, `V₁ = 0`.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
def evenGrading : ZMod 2 → Submodule k V := fun i => if i = 0 then ⊤ else ⊥

/-- The even part of the purely even grading is everything.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem evenGrading_zero : evenGrading k V 0 = ⊤ := if_pos rfl

/-- The odd part of the purely even grading is zero.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem evenGrading_one : evenGrading k V 1 = ⊥ := if_neg (by decide)

variable {k V}

/-- Every vector is even for the purely even grading.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem mem_evenGrading_zero (x : V) : x ∈ evenGrading k V 0 := by
  rw [evenGrading_zero]; trivial

/-- The only odd vector of the purely even grading is `0`.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem eq_zero_of_mem_evenGrading_one {x : V} (h : x ∈ evenGrading k V 1) : x = 0 := by
  rwa [evenGrading_one, Submodule.mem_bot] at h

/-- The two residues mod `2`.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- Additivity of the degree-`0` inclusion, in the form the decomposition needs.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem of_even_add (x y : V) :
    DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x + y, mem_evenGrading_zero _⟩ =
      DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩ +
        DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨y, mem_evenGrading_zero y⟩ :=
  map_add _ (⟨x, mem_evenGrading_zero x⟩ : evenGrading k V 0) ⟨y, mem_evenGrading_zero y⟩

/-- The purely even grading is a decomposition: `x ↦ x` in degree `0`.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
instance evenGrading.decomposition : Decomposition (evenGrading k V) where
  decompose' x := DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩
  left_inv x := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
        (map_zero _)
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases zmod_two_cases i with rfl | rfl
      · exact congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.coe_eta a _)
      · obtain rfl : a = 0 := Subtype.ext (eq_zero_of_mem_evenGrading_one a.2)
        exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
          ((map_zero _).trans (map_zero _).symm)
    | add a b ha hb =>
      rw [map_add]
      dsimp only at ha hb ⊢
      rw [of_even_add, ha, hb]

/-- The degree-`0` component of the purely even grading is the vector itself.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem decompose_evenGrading_zero (x : V) : (decompose (evenGrading k V) x 0 : V) = x :=
  decompose_of_mem_same _ (mem_evenGrading_zero x)

/-- The degree-`1` component of the purely even grading is zero.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem decompose_evenGrading_one (x : V) : (decompose (evenGrading k V) x 1 : V) = 0 :=
  decompose_of_mem_ne _ (mem_evenGrading_zero x) (by decide)

end Even

section Coend

variable {C : Type*} [Category C] [Preadditive C] [Linear (ZMod 2) C] [MonoidalCategory C]
  [BraidedCategory C] (F : SuperFiberFunctor (ZMod 2) C)

open Classical in
/-- The counit of `H` on a generator: `ε [φ ⊗ x] = φ(x)`.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem coendCounit_mk (X : C) (φ : Module.Dual (ZMod 2) (F.toFunctor.obj X))
    (x : F.toFunctor.obj X) :
    F.coendCounit (Submodule.Quotient.mk
      (lof (ZMod 2) C F.CoendSummand X (φ ⊗ₜ[ZMod 2] x))) = φ x := by
  rw [SuperFiberFunctor.coendCounit]
  erw [Submodule.liftQ_apply, toModule_lof]
  simp

/-- The counit of `H` sends the unit to `1`.

See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem coendCounit_coendOne : F.coendCounit F.coendOne = 1 := by
  classical
  rw [SuperFiberFunctor.coendOne, coendCounit_mk]
  have := congrArg (fun f => f.hom (1 : ZMod 2)) (Functor.Monoidal.ε_η F.toFunctor)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using this

end Coend

section Fiber

/-- The fibre functor `FGModuleCat (ZMod 2) ⥤ ModuleCat (ZMod 2)`, the inclusion of the
finite-dimensional spaces.
See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
abbrev vecFiber : FGModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 2) :=
  (ModuleCat.isFG.{0} (ZMod 2)).ι

/-- FACT (1): the fibre functor of `Vec_{𝔽₂} = FGModuleCat (ZMod 2)` with every value purely even,
a super fibre functor over a field of characteristic `2`.
See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
def vecSuperFiber : SuperFiberFunctor (ZMod 2) (FGModuleCat.{0} (ZMod 2)) where
  toFunctor := vecFiber
  monoidal := inferInstance
  additive := inferInstanceAs (forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat.{0} (ZMod 2))).Additive
  linear := (inferInstance :
    Functor.Linear (ZMod 2) (forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat.{0} (ZMod 2))))
  faithful := inferInstance
  preservesFiniteLimits := inferInstanceAs
    (Limits.PreservesFiniteLimits (forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat.{0} (ZMod 2))))
  preservesFiniteColimits := inferInstanceAs
    (Limits.PreservesFiniteColimits (forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat.{0} (ZMod 2))))
  finite X := inferInstanceAs (Module.Finite (ZMod 2) (X : Type))
  grading X := evenGrading (ZMod 2) (vecFiber.obj X)
  decomposition X := inferInstance
  map_decompose f x i := by
    rcases zmod_two_cases i with rfl | rfl
    · rw [decompose_evenGrading_zero, decompose_evenGrading_zero]
    · rw [decompose_evenGrading_one, decompose_evenGrading_one, map_zero]
  μ_mem X Y i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hy, tmul_zero, map_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one hx, zero_tmul, map_zero]; exact zero_mem _
  ε_mem := mem_evenGrading_zero _
  map_braiding X Y i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · have h := congrArg (fun g => (ModuleCat.Hom.hom g) (x ⊗ₜ[ZMod 2] y))
          (Functor.LaxBraided.braided (F := vecFiber) X Y)
        have hb : ((β_ (vecFiber.obj X) (vecFiber.obj Y)).hom).hom (x ⊗ₜ[ZMod 2] y) =
            y ⊗ₜ[ZMod 2] x := rfl
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hb] at h
        rw [h, ZMod.val_zero, mul_zero, pow_zero, one_smul]
      · rw [eq_zero_of_mem_evenGrading_one hy, tmul_zero, map_zero, map_zero, zero_tmul,
          map_zero, smul_zero]
    · rw [eq_zero_of_mem_evenGrading_one hx, zero_tmul, map_zero, map_zero, tmul_zero, map_zero,
        smul_zero]

/-- FACT (1), the coend evaluated: on `H = Coend(F₁)` of `vecSuperFiber`, `ε(1_H) = 1` and
`1_H ≠ 0`; so
`H ≠ 0`.
See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem vecSuperFiber_coendCounit_coendOne :
    vecSuperFiber.coendCounit vecSuperFiber.coendOne = 1 ∧ vecSuperFiber.coendOne ≠ 0 := by
  refine ⟨coendCounit_coendOne _, fun h => ?_⟩
  have := coendCounit_coendOne vecSuperFiber
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- FACT (2): the base field `ZMod 2` is not of characteristic `0`: the source's standing
assumption on `k` fails at FACT (1)'s instance.
See more: EGNO, Tensor categories, §9.11, prose after Theorem 9.11.5, pdf p. 320.
Catalogue: qt-con-underlying-functor-f-and-reconstructed-hopf-algebra-h-coend. -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := fun _ =>
  (Nat.cast_injective (R := ZMod 2)).ne (by decide : (2 : ℕ) ≠ 0) (by decide)

end Fiber

end SuperFiberWidening
