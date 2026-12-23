/-
Khovanov's universal rank two Frobenius system with its gradings.
-/
import Canon.Khovanov.RankTwoGrading

/-!
# The universal graded rank two Frobenius system

A graded Frobenius system of degree `d` has a graded ground ring, included in a graded algebra for
which scalars and products add degrees, the counit lowers and the comultiplication raises degrees
by `d`.  The universal rank two system over `ℤ[h, t]` is one of degree `2`.

## Main definitions

* `KhovanovB.GradedFrobeniusSystem R d`: a graded Frobenius system over `R`.
* `KhovanovB.universalRankTwo`: the system `F₅`.
-/

open scoped TensorProduct QuadraticAlgebra

namespace KhovanovB

universe u v

/-- A graded commutative Frobenius system of degree `d` over `R`: a commutative Frobenius algebra
that contains `R`, its unit map being injective, with gradings of `R` and of the algebra for which
product and scalars add degrees, the counit lowers degrees by `d` and the comultiplication raises
them by `d`.

See more: khovanov-link-homology-frobenius p.4; khovanov-link-homology-frobenius p.1
Convention: the degrees are integers and the parts additive subgroups; the source's systems have `d = 2`, as `ε X = 1` with `X` of degree `2`. -/
structure GradedFrobeniusSystem (R : Type u) [CommRing R] (d : ℤ) where
  /-- The underlying Frobenius system. -/
  toSystem : CommFrobAlgCat.{u, v} R
  /-- The unit map includes the ground ring in the algebra. -/
  algebraMap_injective : Function.Injective (algebraMap R toSystem.carrier)
  /-- The parts of the ground ring. -/
  ringGrading : ℤ → AddSubgroup R
  /-- The parts of the algebra. -/
  grading : ℤ → AddSubgroup toSystem.carrier
  /-- The ground ring is a graded ring. -/
  ringGraded : SetLike.GradedMonoid ringGrading
  /-- The ground ring is the direct sum of its parts. -/
  ringIsInternal : DirectSum.IsInternal ringGrading
  /-- The algebra is a graded ring. -/
  graded : SetLike.GradedMonoid grading
  /-- The algebra is the direct sum of its parts. -/
  isInternal : DirectSum.IsInternal grading
  /-- Degrees add under scalars. -/
  smul_mem : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : toSystem.carrier⦄,
    r ∈ ringGrading i → a ∈ grading j → r • a ∈ grading (i + j)
  /-- The counit lowers degrees by `d`. -/
  counit_mem : ∀ n, ∀ a ∈ grading n,
    Coalgebra.counit (R := R) a ∈ ringGrading (n - d)
  /-- The comultiplication raises degrees by `d`. -/
  comul_mem : ∀ n, ∀ a ∈ grading n,
    Coalgebra.comul (R := R) a ∈ AddSubgroup.closure
      {z | ∃ i j, i + j = n + d ∧ ∃ x ∈ grading i, ∃ y ∈ grading j, z = x ⊗ₜ[R] y}

/-- The ground ring `ℤ[h, t]` of the universal system. -/
abbrev UniversalRing : Type :=
  MvPolynomial (Fin 2) ℤ

/-- The parts of `universalGrading` multiply. -/
theorem mul_mem_universalGrading {i j k : ℤ} {p q : UniversalRing} (hp : p ∈ universalGrading i)
    (hq : q ∈ universalGrading j) (e : i + j = k) : p * q ∈ universalGrading k :=
  e ▸ SetLike.mul_mem_graded hp hq

/-- The algebra of the universal system is the direct sum of its parts. -/
theorem isInternal_universalAlgebraGrading_addSubgroup :
    DirectSum.IsInternal fun n => (universalAlgebraGrading n).toAddSubgroup := by
  have hU := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (DirectSum.Decomposition.isInternal universalGrading)
  suffices DirectSum.IsInternal universalAlgebraGrading from this
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun n => Submodule.disjoint_def.2 fun a ha ha' => ?_, eq_top_iff.2 fun a _ => ?_⟩
  · let f : QuadraticAlgebra UniversalRing universalT universalH →ₗ[ℤ] UniversalRing :=
      (QuadraticAlgebra.reₗ universalT universalH).toAddMonoidHom.toIntLinearMap
    let g : QuadraticAlgebra UniversalRing universalT universalH →ₗ[ℤ] UniversalRing :=
      (QuadraticAlgebra.imₗ universalT universalH).toAddMonoidHom.toIntLinearMap
    have hf : (⨆ (j) (_ : j ≠ n), universalAlgebraGrading j) ≤
        (⨆ (j) (_ : j ≠ n), universalGrading j).comap f :=
      iSup₂_le fun j hj x hx =>
        le_iSup₂ (f := fun j (_ : j ≠ n) => universalGrading j) j hj hx.1
    have hg : (⨆ (j) (_ : j ≠ n), universalAlgebraGrading j) ≤
        (⨆ (j) (_ : j ≠ n - 2), universalGrading j).comap g :=
      iSup₂_le fun j hj x hx =>
        le_iSup₂ (f := fun j (_ : j ≠ n - 2) => universalGrading j) (j - 2) (by omega) hx.2
    exact QuadraticAlgebra.ext (Submodule.disjoint_def.1 (hU.1 n) _ ha.1 (hf ha'))
      (Submodule.disjoint_def.1 (hU.1 (n - 2)) _ ha.2 (hg ha'))
  · let f : UniversalRing →ₗ[ℤ] QuadraticAlgebra UniversalRing universalT universalH :=
      AddMonoidHom.toIntLinearMap
        { toFun := fun p => ⟨p, 0⟩
          map_zero' := rfl
          map_add' := fun p q => QuadraticAlgebra.ext rfl (add_zero 0).symm }
    let g : UniversalRing →ₗ[ℤ] QuadraticAlgebra UniversalRing universalT universalH :=
      AddMonoidHom.toIntLinearMap
        { toFun := fun p => ⟨0, p⟩
          map_zero' := rfl
          map_add' := fun p q => QuadraticAlgebra.ext (add_zero 0).symm rfl }
    have hf : ⊤ ≤ (⨆ n, universalAlgebraGrading n).comap f := hU.2 ▸ iSup_le fun k p hp =>
      Submodule.mem_iSup_of_mem k (show f p ∈ _ from ⟨hp, zero_mem _⟩)
    have hg : ⊤ ≤ (⨆ n, universalAlgebraGrading n).comap g := hU.2 ▸ iSup_le fun k p hp =>
      Submodule.mem_iSup_of_mem (k + 2)
        (show g p ∈ _ from ⟨zero_mem _, by rwa [add_sub_cancel_right]⟩)
    have ha : a = f a.re + g a.im :=
      QuadraticAlgebra.ext (add_zero a.re).symm (zero_add a.im).symm
    rw [ha]
    exact add_mem (hf Submodule.mem_top) (hg Submodule.mem_top)

/-- Khovanov's universal rank two Frobenius system `F₅`: over `ℤ[h, t]`, with `h` and `t` in
degrees `2` and `4`, the algebra `A = ℤ[h, t][X]/(X² - hX - t)` with `X` in degree `2`, the
counit `ε 1 = 0`, `ε X = 1` and its comultiplication, as a graded Frobenius system of degree `2`.

See more: khovanov-link-homology-frobenius p.4
Convention: `ℤ[h, t]` is `MvPolynomial (Fin 2) ℤ` with `h` the variable `0` and `t` the variable `1`; the gradings are `KhovanovB.universalGrading` and `KhovanovB.universalAlgebraGrading`. -/
noncomputable def universalRankTwo : GradedFrobeniusSystem (MvPolynomial (Fin 2) ℤ) 2 where
  toSystem := rankTwoFrobenius universalH universalT
  algebraMap_injective := QuadraticAlgebra.algebraMap_injective
  ringGrading n := (universalGrading n).toAddSubgroup
  grading n := (universalAlgebraGrading n).toAddSubgroup
  ringGraded :=
    { one_mem := SetLike.one_mem_graded universalGrading
      mul_mem := fun _ _ _ _ hp hq => mul_mem_universalGrading hp hq rfl }
  ringIsInternal :=
    DirectSum.Decomposition.isInternal universalGrading
  graded :=
    { one_mem := ⟨SetLike.one_mem_graded universalGrading, zero_mem _⟩
      mul_mem := fun i j (a b : QuadraticAlgebra UniversalRing universalT universalH) ha hb => by
        have hh : universalH ∈ universalGrading 2 := MvPolynomial.isWeightedHomogeneous_X ℤ _ _
        have ht : universalT ∈ universalGrading 4 := MvPolynomial.isWeightedHomogeneous_X ℤ _ _
        refine ⟨?_, ?_⟩
        · change a.re * b.re + universalT * a.im * b.im ∈ universalGrading (i + j)
          exact add_mem (mul_mem_universalGrading ha.1 hb.1 rfl)
            (mul_mem_universalGrading (mul_mem_universalGrading ht ha.2 rfl) hb.2 (by ring))
        · change a.re * b.im + a.im * b.re + universalH * a.im * b.im ∈ universalGrading (i + j - 2)
          exact add_mem (add_mem (mul_mem_universalGrading ha.1 hb.2 (by ring))
            (mul_mem_universalGrading ha.2 hb.1 (by ring)))
            (mul_mem_universalGrading (mul_mem_universalGrading hh ha.2 rfl) hb.2 (by ring)) }
  isInternal := isInternal_universalAlgebraGrading_addSubgroup
  smul_mem i j r a hr ha :=
    ⟨mul_mem_universalGrading hr ha.1 rfl, mul_mem_universalGrading hr ha.2 (by ring)⟩
  counit_mem n a ha := ha.2
  comul_mem n (a : QuadraticAlgebra UniversalRing universalT universalH) ha := by
    have hh : universalH ∈ universalGrading 2 := MvPolynomial.isWeightedHomogeneous_X ℤ _ _
    have ht : universalT ∈ universalGrading 4 := MvPolynomial.isWeightedHomogeneous_X ℤ _ _
    obtain ⟨hr, hs⟩ := ha
    have h0 : ∀ {i : ℤ} {p : UniversalRing}, p ∈ universalGrading i →
        p • (1 : QuadraticAlgebra UniversalRing universalT universalH) ∈
          universalAlgebraGrading i :=
      fun hp => ⟨by simpa using hp, by simp⟩
    have h2 : ∀ {i : ℤ} {p : UniversalRing}, p ∈ universalGrading i →
        p • (ω : QuadraticAlgebra UniversalRing universalT universalH) ∈
          universalAlgebraGrading (i + 2) :=
      fun hp => ⟨by simp, by simpa using hp⟩
    have hω : (ω : QuadraticAlgebra UniversalRing universalT universalH) ∈
        universalAlgebraGrading 2 :=
      ⟨by simp, by simpa using SetLike.one_mem_graded universalGrading⟩
    have h1 : (1 : QuadraticAlgebra UniversalRing universalT universalH) ∈
        universalAlgebraGrading 0 :=
      ⟨by simpa using SetLike.one_mem_graded universalGrading, by simp⟩
    have key : ∀ {i j : ℤ} {x y : QuadraticAlgebra UniversalRing universalT universalH},
        x ∈ universalAlgebraGrading i → y ∈ universalAlgebraGrading j → i + j = n + 2 →
          x ⊗ₜ[UniversalRing] y ∈ AddSubgroup.closure {z | ∃ i j, i + j = n + 2 ∧
            ∃ x ∈ (universalAlgebraGrading i).toAddSubgroup,
              ∃ y ∈ (universalAlgebraGrading j).toAddSubgroup, z = x ⊗ₜ[UniversalRing] y} :=
      fun hx hy e => AddSubgroup.subset_closure ⟨_, _, e, _, hx, _, hy, rfl⟩
    change rankTwoComul universalH universalT a ∈ _
    simp only [rankTwoComul, LinearMap.add_apply, LinearMap.smulRight_apply,
      QuadraticAlgebra.reₗ_apply, QuadraticAlgebra.imₗ_apply, smul_add, smul_sub,
      TensorProduct.smul_tmul', smul_smul]
    exact add_mem (sub_mem (add_mem (key (h0 hr) hω (by ring)) (key (h2 hr) h1 (by ring)))
      (key (h0 (mul_mem_universalGrading hr hh rfl)) h1 (by ring)))
      (add_mem (key (h2 hs) hω (by ring))
        (key (h0 (mul_mem_universalGrading hs ht rfl)) h1 (by ring)))

end KhovanovB
