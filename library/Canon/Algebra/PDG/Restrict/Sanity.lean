/-
Tests for the restriction and the twisted restriction of p-DG modules.
-/
import Canon.Algebra.PDG.Restrict
import Canon.Lemmas.PDG.Fixture
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Algebra.PDG.Module.Sanity
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.Lemmas.PDG.RestrictUnital
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Morita.FreeK0
import Canon.Lemmas.PDG.Morita.RegularTensor
import Canon.Lemmas.PDG.Morita.TwistedRestriction
import Canon.Lemmas.NilHecke.SmallPlus.BlockHom
import Canon.Lemmas.NilHecke.SmallPlus.DotSquare
import Canon.Lemmas.NilHecke.SmallPlus.Generators
import Canon.Lemmas.NilHecke.SmallPlus.TwistIso

/-!
# Tests for restriction and twisted restriction

Over the dual numbers the twist by `ε` turns the regular module into the contractible one; over
`𝔽_p[x]` with `∂ x = x²` every natural multiple `m x` is a twist and twisting by it is multiplying
by `x^m`, as in the source; along the scalars of the matrices of size two the twist by the unit
`E₀₁`, which is not central, makes every module contractible, so its derived functor is zero.
Along the scalars of `𝔽₃[x]` the twist by `x` kills the free module, so the left derived functor is
zero, while the twist by `2 x` has a non-zero value there, which the trivial module also takes in
place of its own twisted restriction.
For the source's inclusions `NH_n ⊗ NH_m → NH_{n+m}` the element `m e₁` of the first `n` dots is a
twist, the crossing of two strands has the differential of the source in the twisted bimodule, and
below `p` strands the derived twisted restriction takes `P⁺_{n+m}` to `P⁺_n ⊠ P⁺_m{-nm}`.
-/

noncomputable section

open CategoryTheory MvPolynomial Module

namespace PDG

namespace RestrictSanity

open Fixture
open ModuleSanity (threeAlg threeGrading mem_threeGrading)

universe u

section Laws

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ}

/-- The identity of a p-DG algebra. -/
def idHom (A : Alg k p δ) : AlgHom A A where
  toNonUnitalAlgHom := NonUnitalAlgHom.id k A.carrier
  map_mem _ _ h := h
  map_d _ := rfl

instance fact_idHom : Fact ((idHom Fixture.baseAlg).toNonUnitalAlgHom 1 = 1) :=
  ⟨rfl⟩

/-- Law. A morphism has degree zero and commutes with the differentials. -/
theorem algHom_spec (φ : AlgHom B A) (i : ℤ) (b : B.carrier) :
    (b ∈ B.grading i → φ.toNonUnitalAlgHom b ∈ A.grading i) ∧ φ.toNonUnitalAlgHom (B.d b) = A.d (φ.toNonUnitalAlgHom b) :=
  ⟨φ.map_mem i b, φ.map_d b⟩

variable [Fact p.Prime] [CharP k p] (φ : AlgHom B A)

/-- Law. With a twist `c` the algebra `A` is a bimodule: `x ↦ ∂ x + c x` is `p`-nilpotent, takes
`1` to `c` and obeys the Leibniz rule for `B` on the left and for `A` on the right. -/
theorem isTwist_bimodule {c : A.carrier} (hc : IsTwist φ c) (b : B.carrier) (x a : A.carrier) :
    A.d 1 + c * 1 = c ∧
      A.d (φ.toNonUnitalAlgHom b * x * a) + c * (φ.toNonUnitalAlgHom b * x * a) =
        φ.toNonUnitalAlgHom (B.d b) * x * a + φ.toNonUnitalAlgHom b * (A.d x + c * x) * a +
          φ.toNonUnitalAlgHom b * x * A.d a ∧
      ((A.d + LinearMap.mulLeft k c) ^ p) x = 0 := by
  have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  refine ⟨by rw [h1, zero_add, mul_one], ?_, by rw [hc.pow_eq_zero, LinearMap.zero_apply]⟩
  rw [A.isPDGAlgebra.leibniz (φ.toNonUnitalAlgHom b * x) a, ← mul_assoc c, add_right_comm, ← add_mul,
    hc.map_mul, add_mul]

/-- Value. The twisted restriction of a module: `b` acts as `φ b`, and `∂ m` becomes
`∂ m + c m`. -/
theorem twistedRestrict_spec {c : A.carrier} (hc : IsTwist φ c) (M : Mod A) (i : ℤ)
    (b : B.carrier) (m : M.carrier) :
    b • (show (M.twistedRestrict φ c hc).carrier from m) = φ.toNonUnitalAlgHom b • m ∧
      (M.twistedRestrict φ c hc).d m = M.d m + c • m ∧
        (M.twistedRestrict φ c hc).grading i = M.grading i :=
  ⟨rfl, rfl, rfl⟩

/-- Value. The tensor functor takes a module to its twisted restriction. -/
theorem twistedRestrict_obj {c : A.carrier} (hc : IsTwist φ c) (M : Mod A) :
    (PDG.twistedBimoduleTensor φ hc).obj M = M.twistedRestrict φ c hc :=
  rfl

/-- Value. The tensor functor keeps the underlying map of a morphism. -/
theorem twistedRestrict_map {c : A.carrier} (hc : IsTwist φ c) {M N : Mod A} (f : M ⟶ N)
    (m : M.carrier) : ((PDG.twistedBimoduleTensor φ hc).map f).toLinearMap m = f.toLinearMap m :=
  rfl

/-- Value. The generator `1` of the bimodule has the differential `c`: the regular module goes to
`A` with `∂ 1 = c`. -/
theorem twistedBimoduleTensor_regular {c : A.carrier} (hc : IsTwist φ c) :
    ((PDG.twistedBimoduleTensor φ hc).obj (Mod.regular A)).d (show A.carrier from 1) = c := by
  show (Mod.regular A).twistD c (show A.carrier from 1) = c
  exact (Mod.twistD_apply _ _ _).trans (by
    show A.d 1 + c * 1 = c
    rw [(isTwist_bimodule φ hc 1 1 1).1])

/-- Value. The tensor functor descends to the homotopy categories. -/
theorem twistedRestrict_homotopy {c : A.carrier} (hc : IsTwist φ c) {M N : Mod A} (f : M ⟶ N) :
    (PDG.twistedBimoduleTensorHomotopy φ hc).map ((Quotient.functor (homotopic A)).map f) =
      (Quotient.functor (homotopic B)).map ((PDG.twistedBimoduleTensor φ hc).map f) :=
  rfl

omit [Fact p.Prime] [CharP k p] in
/-- Value. The restriction of homotopy categories takes the class of a morphism `f` to that of
its restriction to `φ 1 • M`. -/
theorem restrictHomotopy_map {M N : Mod A} (f : M ⟶ N) :
    ∃ g : M.restrict φ ⟶ N.restrict φ, (∀ m, (g.toLinearMap m).1 = f.toLinearMap m.1) ∧
      (restrictHomotopy φ).map ((Quotient.functor (homotopic A)).map f) =
        (Quotient.functor (homotopic B)).map g :=
  ⟨(restrictMod φ).map f, fun _ => rfl, rfl⟩

/-- Value. The restriction of the image of a module is the image of its restriction. -/
theorem restrictDerived_toDerived (M : Mod A) :
    (restrictDerived φ).obj (toDerived M) =
      toDerived (M.restrict φ) :=
  rfl

/-- Value. The restriction has carrier `φ 1 • M`, `b` acts as `φ b` and the differential is that
of `M`. -/
theorem restrict_spec (M : Mod A) (b : B.carrier) (m : (M.restrict φ).carrier) :
    φ.toNonUnitalAlgHom 1 • m.1 = m.1 ∧ (b • m).1 = φ.toNonUnitalAlgHom b • m.1 ∧
      ((M.restrict φ).d m).1 = M.d m.1 :=
  ⟨m.2, rfl, rfl⟩

omit [Fact p.Prime] [CharP k p] in
/-- Give-back. Along the identity the restriction of homotopy categories is the identity. -/
theorem restrictHomotopy_idHom (A : Alg k p δ) :
    Nonempty (restrictHomotopy (idHom A) ≅ 𝟭 (HomotopyCategory A)) := by
  let ψ := idHom A
  let i : restrictMod ψ ≅ 𝟭 (Mod A) := NatIso.ofComponents (fun M =>
    { hom := ⟨{ toFun := fun m => m.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        fun _ _ hm => hm, fun _ => rfl⟩
      inv := ⟨{ toFun := fun (m : M.carrier) => ⟨m, by
                  rw [Mod.mem_cut]; exact one_smul A.carrier m⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl },
        fun _ _ hm => hm, fun _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl
  exact ⟨CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight i (Quotient.functor (homotopic A)))⟩

variable [Fact (φ.toNonUnitalAlgHom 1 = 1)]

/-- Give-back. Along a unital morphism the restriction of a module is the module. -/
theorem restrictDerived_unital (M : Mod A) :
    Nonempty ((restrictDerived φ).obj (toDerived M) ≅
      toDerived (M.twistedRestrict φ 0 (IsTwist.zero φ))) :=
  ⟨((Quotient.functor (homotopic B)) ⋙ (quasiIso B).Q).mapIso (M.restrictUnitalIso φ)⟩

/-- Value. Without a twist the differential is unchanged. -/
theorem restrict_d (M : Mod A) (m : M.carrier) :
    (M.twistedRestrict φ 0 (IsTwist.zero φ)).d m = M.d m :=
  LinearMap.congr_fun (Mod.twistD_zero M) m

/-- Give-back. Without a twist the derived twisted restriction is the restriction. -/
theorem isDerivedTwistedRestriction_zero :
    IsDerivedTwistedRestriction φ (IsTwist.zero φ) (restrictDerived φ) := by
  let G : (quasiIso A).Localization ⥤ (quasiIso B).Localization := restrictDerived φ
  let θ : (quasiIso A).Q ⋙ G ≅
      PDG.twistedBimoduleTensorHomotopy φ (IsTwist.zero φ) ⋙ (quasiIso B).Q :=
    eqToIso (Localization.Construction.fac _ _) ≪≫
      Functor.isoWhiskerRight (restrictHomotopyIso φ) (quasiIso B).Q
  have hG : G.IsRightKanExtension θ.hom :=
    ⟨⟨Limits.IsTerminal.ofUniqueHom
      (fun E => CostructuredArrow.homMk
        (Localization.liftNatTrans (quasiIso A).Q (quasiIso A) ((quasiIso A).Q ⋙ E.left)
          ((quasiIso A).Q ⋙ G) E.left G (E.hom ≫ θ.inv))
        (by
          ext X
          rw [NatTrans.comp_app]
          show (Localization.liftNatTrans (quasiIso A).Q (quasiIso A) ((quasiIso A).Q ⋙ E.left)
            ((quasiIso A).Q ⋙ G) E.left G (E.hom ≫ θ.inv)).app ((quasiIso A).Q.obj X) ≫
              θ.hom.app X = E.hom.app X
          simp [Localization.Lifting.iso]))
      fun E η => by
        ext1
        refine Localization.natTrans_ext (quasiIso A).Q (quasiIso A) fun X => ?_
        have h := NatTrans.congr_app (CostructuredArrow.w η) X
        change η.left.app ((quasiIso A).Q.obj X) ≫ θ.hom.app X = E.hom.app X at h
        show η.left.app ((quasiIso A).Q.obj X) = (Localization.liftNatTrans (quasiIso A).Q
          (quasiIso A) ((quasiIso A).Q ⋙ E.left) ((quasiIso A).Q ⋙ G) E.left G
            (E.hom ≫ θ.inv)).app ((quasiIso A).Q.obj X)
        simp only [Localization.liftNatTrans_app, NatTrans.comp_app, ← h]
        simp [Localization.Lifting.iso]
        exact ((Category.assoc _ _ _).trans ((congrArg (η.left.app _ ≫ ·)
          (θ.hom_inv_id_app X)).trans (Category.comp_id _))).symm⟩⟩
  exact ⟨θ.hom, ⟨hG⟩⟩

end Laws

/-- Example. The identity is a morphism and the zero map of algebras to the field is one, as the
degree and the differential allow: `a + b ε ↦ a` on the dual numbers. -/
theorem exists_algHom_fst :
    ∃ φ : AlgHom dualAlg baseAlg, ∀ x : D, φ.toNonUnitalAlgHom x = x.fst :=
  ⟨{ toNonUnitalAlgHom := (TrivSqZeroExt.fstHom K K K).toNonUnitalAlgHom
     map_mem := fun i x hx => by
       change (x : D) ∈ dualGrading i at hx
       show (x : D).fst ∈ pieces ⊤ ⊥ i
       rcases eq_or_ne i 0 with rfl | hi
       · simp [pieces]
       · have : (x : D).fst = 0 := by_contra fun h => hi ((mem_dualGrading.1 hx).1 h)
         rw [this]
         exact zero_mem _
     map_d := fun _ => by simp }, fun _ => rfl⟩

/-- The dual numbers with `ε` in degree `-1` and the differential `∂ ε = 1`. -/
abbrev contractAlg : Alg K 2 1 where
  carrier := D
  grading i := dualGrading (-i)
  d := (Algebra.linearMap K D).comp (TrivSqZeroExt.sndHom K K)
  isPDGAlgebra :=
    { graded :=
        { one_mem := by simp [mem_dualGrading]
          mul_mem := fun i j a b ha hb => by
            rw [neg_add]
            exact dualAlg.isPDGAlgebra.graded.mul_mem ha hb }
      isInternal := by
        have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
          isInternal_dualGrading
        refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          (h.1.comp neg_injective) ?_
        rw [← h.2]
        exact (Equiv.neg ℤ).iSup_comp (g := dualGrading)
      leibniz := fun a b => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, mul_comm, add_comm]
        · simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, mul_comm,
            CharTwo.add_self_eq_zero]
      map_mem := fun i a ha => by
        change (a : D) ∈ dualGrading (-i) at ha
        show TrivSqZeroExt.inl (a : D).snd ∈ dualGrading (-(i + 1))
        rw [mem_dualGrading] at ha ⊢
        refine ⟨fun h => ?_, fun h => absurd (by simp) h⟩
        rw [neg_add, ha.2 (by simpa using h)]
        norm_num
      pow_eq_zero := LinearMap.ext fun x => by
        simp [pow_two, TrivSqZeroExt.algebraMap_eq_inl] }

/-- Non-example. `a + b ε ↦ a` does not commute with `∂ ε = 1`. -/
theorem not_exists_algHom_d :
    ¬ ∃ φ : AlgHom contractAlg baseAlg, ∀ x : D, φ.toNonUnitalAlgHom x = x.fst := fun ⟨φ, hφ⟩ => by
  have h := φ.map_d (DualNumber.eps : D)
  rw [hφ] at h
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h

/-- The dual numbers with `ε` in degree `-1` and the differential zero. -/
abbrev negAlg : Alg K 2 1 where
  carrier := D
  grading i := dualGrading (-i)
  d := 0
  isPDGAlgebra :=
    { graded := contractAlg.isPDGAlgebra.graded
      isInternal := contractAlg.isPDGAlgebra.isInternal
      leibniz := fun a b => by simp
      map_mem := fun i a _ => zero_mem _
      pow_eq_zero := by simp }

/-- Non-example. The identity changes the degree of `ε` between the two gradings. -/
theorem not_exists_algHom_degree :
    ¬ ∃ φ : AlgHom negAlg dualAlg, ∀ x : D, φ.toNonUnitalAlgHom x = x := fun ⟨φ, hφ⟩ => by
  have hm : (DualNumber.eps : D) ∈ dualGrading (- -1) := mem_dualGrading.2 (by simp)
  have h := φ.map_mem (-1) (DualNumber.eps : D) hm
  rw [hφ] at h
  simp [mem_dualGrading] at h

/-- Example. `ε` twists the identity of the dual numbers. -/
theorem isTwist_eps : IsTwist (idHom dualAlg) (DualNumber.eps : D) :=
  .of_pow_apply_one rfl (mem_dualGrading.2 (by simp)) (fun b => mul_comm (DualNumber.eps : D) b)
    (by simp [pow_two, LinearMap.mulLeft_apply])

/-- Value. The twist by `ε` of the dual numbers is the module with differential `ε`. -/
theorem twistedRestrict_eps (M : Mod dualAlg) (m : M.carrier) :
    (M.twistedRestrict (idHom dualAlg) (DualNumber.eps : D) isTwist_eps).d m =
      M.d m + smulOf M (DualNumber.eps : D) m :=
  rfl

/-- Value. The functor twists the module with differential `ε` by `ε`. -/
theorem twistedRestrict_obj_eps :
    (PDG.twistedBimoduleTensor (idHom dualAlg) isTwist_eps).obj twistMod =
      twistMod.twistedRestrict (idHom dualAlg) (DualNumber.eps : D) isTwist_eps :=
  twistedRestrict_obj _ _ _

/-- Non-example. `1` has the wrong degree to twist. -/
theorem not_isTwist_one : ¬ IsTwist (idHom dualAlg) (1 : D) := fun h => by
  have h' : (1 : D) ∈ dualGrading 1 := h.mem
  simp [mem_dualGrading] at h'

/-- The polynomials over `𝔽_p` in a variable of degree `2`, with `∂ x = x²`. -/
abbrev polyAlg (p : ℕ) [Fact p.Prime] : Alg (ZMod p) p 2 where
  carrier := MvPolynomial (Fin 1) (ZMod p)
  grading := polyGrading (ZMod p)
  d := polyDif (ZMod p)
  isPDGAlgebra := isPDGAlgebra_polyDif (ZMod p) p

/-- Example. Every natural multiple of `x` twists, as `m (m + 1) ⋯ (m + p - 1) = 0` in `𝔽_p`. -/
theorem isTwist_poly (p : ℕ) [Fact p.Prime] (m : ℕ) :
    IsTwist (idHom (polyAlg p))
      (monomial (Finsupp.single 0 1) (m : ZMod p) : MvPolynomial (Fin 1) (ZMod p)) := by
  refine .of_pow_apply_one rfl ((mem_weightedHomogeneousSubmodule _ _ _ _).2
    (isWeightedHomogeneous_monomial _ _ _ (by simp [Finsupp.weight_single])))
    (fun b => mul_comm _ b) ?_
  have key : ∀ i : ℕ, ((polyDif (ZMod p) + LinearMap.mulLeft (ZMod p)
      (monomial (Finsupp.single 0 1) (m : ZMod p)) :
        MvPolynomial (Fin 1) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin 1) (ZMod p)) ^ i) 1 =
      monomial (Finsupp.single 0 i) ((m.ascFactorial i : ℕ) : ZMod p) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.add_apply, polyDif_monomial,
        LinearMap.mulLeft_apply, monomial_mul, ← Finsupp.single_add, add_comm 1 i,
        ← map_add, Nat.ascFactorial_succ]
      congr 1
      push_cast
      ring
  show ((polyDif (ZMod p) + LinearMap.mulLeft (ZMod p)
    (monomial (Finsupp.single 0 1) (m : ZMod p)) :
      MvPolynomial (Fin 1) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin 1) (ZMod p)) ^ p) 1 = 0
  rw [key, (CharP.cast_eq_zero_iff (ZMod p) p _).2
    ((Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl).trans
      (Nat.factorial_dvd_ascFactorial _ _))]
  simp

/-- The polynomials over `𝔽₂` in a variable of degree `2`, with zero differential. -/
abbrev constAlg : Alg (ZMod 2) 2 2 where
  carrier := MvPolynomial (Fin 1) (ZMod 2)
  grading := polyGrading (ZMod 2)
  d := 0
  isPDGAlgebra :=
    { graded := (polyDif_spec (ZMod 2)).1
      isInternal := (polyDif_spec (ZMod 2)).2.1
      leibniz := fun a b => by simp
      map_mem := fun i a _ => zero_mem _
      pow_eq_zero := by simp }

/-- Non-example. With zero differential `x` is no twist: `x² ≠ 0`. -/
theorem not_isTwist_X : ¬ IsTwist (idHom constAlg) (X 0 : MvPolynomial (Fin 1) (ZMod 2)) :=
  fun h => by
  have h' : ((LinearMap.mulLeft (ZMod 2) (X 0 : MvPolynomial (Fin 1) (ZMod 2)) :
      MvPolynomial (Fin 1) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin 1) (ZMod 2)) ^ 2) 1 = 0 := by
    rw [← zero_add (LinearMap.mulLeft (ZMod 2) (X 0 : MvPolynomial (Fin 1) (ZMod 2)))]
    exact h.pow_apply_one
  simp [pow_two] at h'

/-- Non-example. `ε` of degree `-1` has the wrong degree to twist, though `ε² = 0`. -/
theorem not_isTwist_degree : ¬ IsTwist (idHom negAlg) (DualNumber.eps : D) := fun h => by
  have h' : (DualNumber.eps : D) ∈ dualGrading (-1) := h.mem
  simp [mem_dualGrading] at h'

/-- Non-example. The functor that is constantly zero is not the restriction along the identity of
the field. -/
theorem not_isDerivedTwistedRestriction_const :
    ¬ IsDerivedTwistedRestriction (idHom baseAlg) (IsTwist.zero (idHom baseAlg))
      ((Functor.const (quasiIso baseAlg).Localization).obj (toDerived (zeroMod baseAlg))) := by
  rintro ⟨θ, hθ⟩
  obtain ⟨θ', hθ'⟩ := isDerivedTwistedRestriction_zero (idHom baseAlg)
  have := hθ
  have := hθ'
  let M := pointMod.twistedRestrict (idHom baseAlg) 0 (IsTwist.zero (idHom baseAlg))
  have i := (Functor.leftDerivedUnique _ _ θ θ' (quasiIso baseAlg)).app (toDerived pointMod)
  have j : Nonempty (toDerived pointMod ≅ toDerived M) :=
    ⟨((Quotient.functor (homotopic baseAlg)) ⋙ (quasiIso baseAlg).Q).mapIso
      { hom :=
          { toLinearMap :=
              { toFun := fun m => m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            map_mem := fun _ _ h => h
            map_d := fun m => (restrict_d (idHom baseAlg) pointMod m).symm }
        inv :=
          { toLinearMap :=
              { toFun := fun m => m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            map_mem := fun _ _ h => h
            map_d := fun m => restrict_d (idHom baseAlg) pointMod m }
        hom_inv_id := rfl
        inv_hom_id := rfl }⟩
  exact ModuleSanity.not_iso_zero_point
    ⟨j.some ≪≫ (restrictDerived_unital (idHom baseAlg) pointMod).some.symm ≪≫ i.symm⟩

/-- Value. Twisted by `m x`, the regular module over `𝔽_p[x]` is the ideal of `x^m`: the map
`f ↦ x^m f` intertwines the differentials, is injective and has the ideal as image. -/
theorem twistedRestrict_poly (p : ℕ) [Fact p.Prime] (m : ℕ) (f : MvPolynomial (Fin 1) (ZMod p)) :
    polyDif (ZMod p) (monomial (Finsupp.single 0 m) 1 * f) =
      monomial (Finsupp.single 0 m) 1 * (show MvPolynomial (Fin 1) (ZMod p) from
        ((Mod.regular (polyAlg p)).twistedRestrict (idHom (polyAlg p)) _ (isTwist_poly p m)).d f) := by
  show _ = _ * (polyDif (ZMod p) f + monomial (Finsupp.single 0 1) (m : ZMod p) * f)
  rw [(polyDif_spec (ZMod p)).2.2.1 (monomial (Finsupp.single 0 m) 1) f, polyDif_monomial, mul_add,
    ← mul_assoc, monomial_mul, one_mul, mul_one, ← Finsupp.single_add, add_comm]

/-- Value. The same for the tensor functor: over `𝔽_p[x]` it takes the regular module, twisted by
`m x`, to one that multiplication by `x^m` carries into the polynomials. -/
theorem twistedBimoduleTensor_poly (p : ℕ) [Fact p.Prime] (m : ℕ)
    (f : MvPolynomial (Fin 1) (ZMod p)) :
    polyDif (ZMod p) (monomial (Finsupp.single 0 m) 1 * f) =
      monomial (Finsupp.single 0 m) 1 * (show MvPolynomial (Fin 1) (ZMod p) from
        ((PDG.twistedBimoduleTensor (idHom (polyAlg p)) (isTwist_poly p m)).obj
          (Mod.regular (polyAlg p))).d f) :=
  twistedRestrict_poly p m f

/-- A linear map over a p-DG algebra, from its values. -/
def linearMapOf {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N : Mod A} (f : M.carrier → N.carrier)
    (h₁ : ∀ x y, f (x + y) = f x + f y) (h₂ : ∀ (a : A.carrier) x, f (a • x) = a • f x) :
    M.carrier →ₗ[A.carrier] N.carrier where
  toFun := f
  map_add' := h₁
  map_smul' := h₂

/-- The inclusion of the scalars in the matrices. -/
def scalarHom : AlgHom baseAlg matAlg where
  toNonUnitalAlgHom := (Algebra.ofId K M₂).toNonUnitalAlgHom
  map_mem i b hb r s h := by
    change (b : K) ∈ pieces ⊤ ⊥ i at hb
    change (algebraMap K M₂ b) r s ≠ 0 at h
    rw [Matrix.algebraMap_matrix_apply] at h
    split_ifs at h with h'
    · rcases eq_or_ne i 0 with rfl | hi
      · simp [h']
      · exact absurd (by simpa [pieces, hi] using hb) h
    · exact absurd rfl h
  map_d b := by simp

instance fact_scalarHom : Fact (scalarHom.toNonUnitalAlgHom 1 = 1) :=
  ⟨map_one (Algebra.ofId K M₂)⟩

/-- Example. The unit `E₀₁` twists the scalars of the matrices and does not commute with the
matrices. -/
theorem isTwist_mat :
    IsTwist scalarHom (Matrix.single 0 1 1 : M₂) ∧
      ¬ Commute (Matrix.single 0 1 1 : M₂) (Matrix.single 1 0 1) := by
  refine ⟨.of_pow_apply_one (map_one (Algebra.ofId K M₂)) (fun r s h => ?_) (fun b => (Algebra.commutes (b : K) _).symm) ?_,
    fun h => ?_⟩
  · have := single_mem_matGrading 0 1 1 r s h
    simpa using this
  · simp [pow_two, LinearMap.mulLeft_apply]
  · have := congrArg (fun a : M₂ => a 0 0) h.eq
    simp at this

/-- Non-example. `E₀₁` does not twist the identity of the matrices: it is not central. -/
theorem not_isTwist_mat : ¬ IsTwist (idHom matAlg) (Matrix.single 0 1 1 : M₂) := fun h => by
  have := congrArg (fun a : M₂ => a 0 0) (h.commute (Matrix.single 1 0 1 : M₂)).eq
  simp [idHom] at this

/-- The unit with which the twist by `E₀₁` is contracted. -/
theorem anticommute_units :
    (Matrix.single 0 1 1 : M₂) * Matrix.single 1 0 1 + Matrix.single 1 0 1 * Matrix.single 0 1 1 =
      1 := by
  decide

/-- The scalars placed in the upper left corner of the matrices. -/
def cornerHom : AlgHom baseAlg matAlg where
  toNonUnitalAlgHom :=
    { toFun := fun b : K => (Matrix.single 0 0 b : M₂)
      map_smul' := fun r b => (Matrix.smul_single r 0 0 (b : K)).symm
      map_zero' := Matrix.single_zero 0 0
      map_add' := fun a b => Matrix.single_add 0 0 (a : K) b
      map_mul' := fun a b => (Matrix.single_mul_single_same (a : K) 0 0 0 b).symm }
  map_mem i b hb r s h := by
    change (b : K) ∈ pieces ⊤ ⊥ i at hb
    change (Matrix.single 0 0 (b : K) : M₂) r s ≠ 0 at h
    rw [Matrix.single_apply] at h
    split_ifs at h with h'
    · rcases eq_or_ne i 0 with rfl | hi
      · simp [← h'.1, ← h'.2]
      · exact absurd (by simpa [pieces, hi] using hb) h
    · exact absurd rfl h
  map_d b := Matrix.single_zero 0 0

/-- Example. A morphism that is not unital: `1` goes to the idempotent `E₀₀`, and the restriction of
the matrices holds `E₀₁` but not `E₁₀`. -/
theorem cornerHom_spec :
    cornerHom.toNonUnitalAlgHom 1 ≠ 1 ∧
      (Matrix.single 0 1 1 : M₂) ∈ (Mod.regular matAlg).cut cornerHom ∧
      (Matrix.single 1 0 1 : M₂) ∉ (Mod.regular matAlg).cut cornerHom := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · exact one_ne_zero (α := K) (congrArg (fun a : M₂ => a 1 1) h).symm
  · show (Matrix.single 0 0 1 : M₂) * Matrix.single 0 1 1 = Matrix.single 0 1 1
    simp
  · have h' : (Matrix.single 0 0 1 : M₂) * Matrix.single 1 0 1 = Matrix.single 1 0 1 := h
    simpa using congrArg (fun a : M₂ => a 1 0) h'

/-- Value. The restriction keeps the degrees: `E₀₁` has degree one. -/
theorem restrict_corner_degree :
    (⟨(Matrix.single 0 1 1 : M₂), cornerHom_spec.2.1⟩ : ((Mod.regular matAlg).restrict cornerHom).carrier) ∈
      ((Mod.regular matAlg).restrict cornerHom).grading 1 :=
  single_mem_matGrading 0 1 1

/-- An element that commutes with the image of `φ` acts linearly on the twisted restriction. -/
def actionMap {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
    (φ : AlgHom B A) {c : A.carrier} (hc : IsTwist φ c) (e : A.carrier)
    (he : ∀ b, Commute e (φ.toNonUnitalAlgHom b)) (M : Mod A) :
    (M.twistedRestrict φ c hc).carrier →ₗ[B.carrier] (M.twistedRestrict φ c hc).carrier where
  toFun := fun (x : M.carrier) => e • x
  map_add' := fun (x y : M.carrier) => smul_add e x y
  map_smul' b := fun (x : M.carrier) => by
    show e • φ.toNonUnitalAlgHom b • x = φ.toNonUnitalAlgHom b • e • x
    rw [smul_smul, smul_smul, (he b).eq]

/-- An element `e` with `∂ e = 0` and `c e + e c = 1` contracts every twist by `c` in
characteristic two. -/
theorem contraction_eq {A : Alg K 2 1} (M : Mod A) {c e : A.carrier} (he : A.d e = 0)
    (h1 : c * e + e * c = 1) (x : M.carrier) :
    x = smulOf M e (M.twistD c x) + M.twistD c (smulOf M e x) := by
  have e2 : ∀ y : M.carrier, y + y = 0 := fun y => by
    rw [← two_smul K y, show (2 : K) = 0 from rfl, zero_smul]
  have hd : M.d (e • x) = e • M.d x := by rw [M.leibniz, he, zero_smul, zero_add]
  simp only [smulOf, Mod.twistD_apply, hd, smul_add, smul_smul]
  rw [add_add_add_comm, e2, zero_add, ← add_smul, add_comm (e * c), h1, one_smul]

/-- Twisted by `E₀₁` along the scalars every module over the matrices is contracted by `E₁₀`. -/
theorem homotopic_zero_mat (M : Mod matAlg)
    (f : M.twistedRestrict scalarHom _ isTwist_mat.1 ⟶ M.twistedRestrict scalarHom _ isTwist_mat.1)
    (hf : ∀ x, f.toLinearMap x = 0) :
    homotopic baseAlg f (𝟙 _) := by
  refine ⟨actionMap scalarHom isTwist_mat.1 (Matrix.single 1 0 1 : M₂)
      (fun b => (Algebra.commutes (b : K) (Matrix.single 1 0 1 : M₂)).symm) M,
    fun i (x : M.carrier) (hx : x ∈ M.grading i) => ?_, fun (x : M.carrier) => ?_⟩
  · have h : (Matrix.single 1 0 1 : M₂) ∈ matGrading (-1) := single_mem_matGrading 1 0 1
    show smulOf M (Matrix.single 1 0 1 : M₂) x ∈ M.grading (i - (((2 : ℕ) : ℤ) - 1) * 1)
    have h' := M.smul_mem h hx
    rw [show (i - (((2 : ℕ) : ℤ) - 1) * 1) = -1 + i by norm_num; ring]
    exact h'
  · have e2 : ∀ y : M.carrier, y + y = 0 := fun y => by
      rw [← two_smul K y, show (2 : K) = 0 from rfl, zero_smul]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, Nat.reduceSub]
    show (show M.carrier from f.toLinearMap x) - x =
      smulOf M (Matrix.single 1 0 1 : M₂) (M.twistD _ x) +
        M.twistD _ (smulOf M (Matrix.single 1 0 1 : M₂) x)
    rw [show (show M.carrier from f.toLinearMap x) = 0 from hf x, zero_sub,
      neg_eq_of_add_eq_zero_right (e2 x)]
    exact contraction_eq M rfl anticommute_units x

/-- Value. Twisted by `E₀₁` along the scalars every module over the matrices is zero in the homotopy
category. -/
theorem twistedRestrict_mat_iso_zero (M : Mod matAlg) :
    Nonempty ((PDG.twistedBimoduleTensorHomotopy scalarHom isTwist_mat.1).obj
        ((Quotient.functor (homotopic matAlg)).obj M) ≅
      (Quotient.functor (homotopic baseAlg)).obj (zeroMod baseAlg)) := by
  let N := M.twistedRestrict scalarHom _ isTwist_mat.1
  let toZero : N ⟶ zeroMod baseAlg := ⟨0, fun _ _ _ => zero_mem _, fun _ => by simp⟩
  refine ⟨⟨(Quotient.functor _).map toZero, (Quotient.functor _).map (fromZero N), ?_, ?_⟩⟩
  · exact ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (CategoryTheory.Quotient.sound _ (f₁ := toZero ≫ fromZero N) (f₂ := 𝟙 N)
        (homotopic_zero_mat M _ fun _ => rfl))).trans (CategoryTheory.Functor.map_id _ _)
  · exact ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ (Mod.Hom.ext
      (LinearMap.ext fun (_ : PUnit) => @Subsingleton.elim PUnit _ _ _)))).trans
        (CategoryTheory.Functor.map_id _ _)

/-- The zero object of the derived category of the field. -/
abbrev zeroObj : (quasiIso baseAlg).Localization :=
  (quasiIso baseAlg).Q.obj ((Quotient.functor (homotopic baseAlg)).obj (zeroMod baseAlg))

/-- The morphism to the zero module. -/
def toZero {A : Alg K 2 1} (N : Mod A) : N ⟶ zeroMod A :=
  ⟨0, fun _ _ _ => zero_mem _, fun _ => by simp⟩

/-- A morphism to the zero module is unique. -/
theorem toZero_ext {A : Alg K 2 1} {N : Mod A} (u v : N ⟶ zeroMod A) : u = v :=
  Mod.Hom.ext (LinearMap.ext fun _ => @Subsingleton.elim PUnit _ _ _)

/-- A map to the zero module is unique in the homotopy category. -/
theorem toZero_unique {N : Mod baseAlg}
    (u v : (Quotient.functor (homotopic baseAlg)).obj N ⟶
      (Quotient.functor (homotopic baseAlg)).obj (zeroMod baseAlg)) : u = v := by
  obtain ⟨u, rfl⟩ := (Quotient.functor (homotopic baseAlg)).map_surjective u
  obtain ⟨v, rfl⟩ := (Quotient.functor (homotopic baseAlg)).map_surjective v
  exact congrArg _ (toZero_ext u v)

/-- The map to the zero module. -/
def toZeroMap (N : HomotopyCategory baseAlg) :
    N ⟶ (Quotient.functor (homotopic baseAlg)).obj (zeroMod baseAlg) :=
  (Quotient.functor (homotopic baseAlg)).map (toZero N.as)

/-- The zero object is terminal in the derived category. -/
theorem zeroObj_unique {X : (quasiIso baseAlg).Localization} (f g : X ⟶ zeroObj) : f = g := by
  let τ : (quasiIso baseAlg).Q ⟶ (quasiIso baseAlg).Q ⋙
      (Functor.const (quasiIso baseAlg).Localization).obj zeroObj :=
    { app := fun N => (quasiIso baseAlg).Q.map (toZeroMap N)
      naturality := fun N N' u =>
        ((quasiIso baseAlg).Q.map_comp _ _).symm.trans
          ((congrArg _ (toZero_unique (u ≫ toZeroMap N') (toZeroMap N))).trans
            (Category.comp_id _).symm) }
  let σ : 𝟭 (quasiIso baseAlg).Localization ⟶
      (Functor.const (quasiIso baseAlg).Localization).obj zeroObj :=
    Localization.liftNatTrans (quasiIso baseAlg).Q (quasiIso baseAlg) (quasiIso baseAlg).Q
      ((quasiIso baseAlg).Q ⋙ (Functor.const _).obj zeroObj) (𝟭 _) _ τ
  have hσ : σ.app zeroObj = 𝟙 zeroObj := by
    show (Localization.liftNatTrans _ _ _ _ _ _ τ).app ((quasiIso baseAlg).Q.obj _) = _
    refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ _).trans ?_
    simp only [τ, show toZeroMap ((Quotient.functor (homotopic baseAlg)).obj (zeroMod baseAlg)) =
      𝟙 _ from toZero_unique _ _]
    simp [Localization.Lifting.iso]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans
      ((quasiIso baseAlg).Q.map_id _))
  have hn : ∀ h : X ⟶ zeroObj, h = σ.app X := fun h => by
    have := σ.naturality h
    rw [hσ] at this
    exact (Category.comp_id _).symm.trans (this.trans (Category.comp_id _))
  rw [hn f, hn g]

/-- Example. The derived restriction twisted by `E₀₁` along the scalars of the matrices is the zero
functor, although the twist is not zero. -/
theorem isDerivedTwistedRestriction_mat :
    IsDerivedTwistedRestriction scalarHom isTwist_mat.1
      ((Functor.const (quasiIso matAlg).Localization).obj zeroObj) := by
  have i : ∀ N, Nonempty (zeroObj ≅
      (PDG.twistedBimoduleTensorHomotopy scalarHom isTwist_mat.1 ⋙ (quasiIso baseAlg).Q).obj N) := fun N =>
    ⟨(quasiIso baseAlg).Q.mapIso (twistedRestrict_mat_iso_zero N.as).some.symm⟩
  have uniq : ∀ {X} (N), Subsingleton (X ⟶
      (PDG.twistedBimoduleTensorHomotopy scalarHom isTwist_mat.1 ⋙ (quasiIso baseAlg).Q).obj N) := fun N =>
    ⟨fun f g => (cancel_mono (i N).some.inv).1 (zeroObj_unique _ _)⟩
  let θ : (quasiIso matAlg).Q ⋙ (Functor.const (quasiIso matAlg).Localization).obj zeroObj ⟶
      PDG.twistedBimoduleTensorHomotopy scalarHom isTwist_mat.1 ⋙ (quasiIso baseAlg).Q :=
    { app := fun N => (i N).some.hom
      naturality := fun N N' f => (uniq N').elim _ _ }
  refine ⟨θ, ⟨⟨⟨Limits.IsTerminal.ofUniqueHom (fun E => CostructuredArrow.homMk
    { app := fun X => ((quasiIso baseAlg).Q.map (toZeroMap _) : _ ⟶ zeroObj)
      naturality := fun X Y f => zeroObj_unique _ _ } ?_) fun E η => ?_⟩⟩⟩⟩
  · exact NatTrans.ext (funext fun N => (uniq N).elim _ _)
  · exact CostructuredArrow.hom_ext _ _ (NatTrans.ext (funext fun X => zeroObj_unique _ _))

/-- The scalars act on the entries. -/
theorem algebraMap_mul_apply (b : K) (y : M₂) : (algebraMap K M₂ b * y) 0 0 = b * y 0 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The scalar matrices as a morphism of modules over the base field. -/
theorem exists_retract :
    ∃ (u : pointMod ⟶ (Mod.regular matAlg).twistedRestrict scalarHom 0 (IsTwist.zero scalarHom))
      (v : (Mod.regular matAlg).twistedRestrict scalarHom 0 (IsTwist.zero scalarHom) ⟶ pointMod),
      u ≫ v = 𝟙 pointMod := by
  let N := (Mod.regular matAlg).twistedRestrict scalarHom 0 (IsTwist.zero scalarHom)
  have hd : ∀ y : N.carrier, N.d y = (0 : M₂) := fun y =>
    (restrict_d scalarHom (Mod.regular matAlg) y).trans rfl
  have h₂ : ∀ (b : baseAlg.carrier) (y : N.carrier),
      ((show M₂ from smulOf N b y) 0 0 : K) = smulOf pointMod b ((show M₂ from y) 0 0) := fun b y => by
    show ((algebraMap K M₂ b) * (show M₂ from y)) 0 0 = b * (show M₂ from y) 0 0
    exact algebraMap_mul_apply b y
  refine ⟨⟨linearMapOf (M := pointMod) (N := N) (fun a : K => (algebraMap K M₂ a : M₂))
      (fun a b => map_add _ a b) (fun a b => map_mul (algebraMap K M₂) a b),
      fun i a ha => ?_, fun a => ?_⟩,
    ⟨linearMapOf (M := N) (N := pointMod) (fun y => ((show M₂ from y) 0 0 : K)) (fun y z => rfl) h₂,
      fun i y hy => ?_, fun y => ?_⟩, ?_⟩
  · exact scalarHom.map_mem i a ha
  · exact (map_zero (algebraMap K M₂)).trans (hd _).symm
  · show ((show M₂ from y) 0 0 : K) ∈ pieces ⊤ ⊥ i
    rcases eq_or_ne i 0 with rfl | hi
    · simp [pieces]
    · rw [show (show M₂ from y) 0 0 = 0 from by_contra fun h => hi (by simpa using (hy 0 0 h).symm)]
      exact zero_mem _
  · exact congrArg (fun m : M₂ => m 0 0) (hd y)
  · exact Mod.Hom.ext (LinearMap.ext fun a : K => by
      show (algebraMap K M₂ a) 0 0 = a
      simp [Matrix.algebraMap_matrix_apply])

/-- Value. The untwisted restriction of the matrices along the scalars is not zero. -/
theorem restrictDerived_mat_ne_zero :
    ¬ Nonempty ((restrictDerived scalarHom).obj (toDerived (Mod.regular matAlg)) ≅ zeroObj) := by
  rintro ⟨e'⟩
  let e := (restrictDerived_unital scalarHom (Mod.regular matAlg)).some.symm ≪≫ e'
  obtain ⟨u, v, huv⟩ := exists_retract
  let F := Quotient.functor (homotopic baseAlg) ⋙ (quasiIso baseAlg).Q
  have h : F.map u ≫ F.map v = 𝟙 _ := by rw [← F.map_comp, huv, F.map_id]
  refine ModuleSanity.not_iso_zero_point ⟨⟨F.map u ≫ e.hom, e.inv ≫ F.map v, ?_, zeroObj_unique _ _⟩⟩
  exact (Category.assoc _ _ _).trans ((congrArg (F.map u ≫ ·) (e.hom_inv_id_assoc _)).trans h)

/-- Value. The restriction to the scalars is not zero already in the homotopy category. -/
theorem restrictHomotopy_mat_ne_zero :
    ¬ Nonempty ((restrictHomotopy scalarHom).obj
        ((Quotient.functor (homotopic matAlg)).obj (Mod.regular matAlg)) ≅
      (Quotient.functor (homotopic baseAlg)).obj (zeroMod baseAlg)) :=
  fun ⟨e⟩ => restrictDerived_mat_ne_zero ⟨(quasiIso baseAlg).Q.mapIso e⟩

/-- The corner of the matrices is a retract of its restriction. -/
theorem restrictDerived_corner_ne_zero :
    ¬ Nonempty ((restrictDerived cornerHom).obj (toDerived (Mod.regular matAlg)) ≅ zeroObj) := by
  rintro ⟨e⟩
  let N := (Mod.regular matAlg).restrict cornerHom
  have he : ∀ a : K, (Matrix.single 0 0 a : M₂) ∈ (Mod.regular matAlg).cut cornerHom := fun a => by
    show (Matrix.single 0 0 1 : M₂) * Matrix.single 0 0 a = Matrix.single 0 0 a
    simp
  let u : pointMod ⟶ N :=
    { toLinearMap := linearMapOf (M := pointMod) (N := N) (fun a : K => ⟨_, he a⟩)
        (fun a b => Subtype.ext (Matrix.single_add 0 0 (a : K) b))
        (fun a b => Subtype.ext (Matrix.single_mul_single_same (a : K) 0 0 0 b).symm)
      map_mem := fun i a ha => cornerHom.map_mem i a ha
      map_d := fun a => Subtype.ext (Matrix.single_zero 0 0) }
  let v : N ⟶ pointMod :=
    { toLinearMap := linearMapOf (M := N) (N := pointMod) (fun y => ((show M₂ from y.1) 0 0 : K))
        (fun y z => rfl) (fun b y => by
          show ((Matrix.single 0 0 (b : K) : M₂) * (show M₂ from y.1)) 0 0 =
            (b : K) * (show M₂ from y.1) 0 0
          exact Matrix.single_mul_apply_same _ _ _ _ _)
      map_mem := fun i y hy => by
        show ((show M₂ from y.1) 0 0 : K) ∈ pieces ⊤ ⊥ i
        rcases eq_or_ne i 0 with rfl | hi
        · simp [pieces]
        · rw [show (show M₂ from y.1) 0 0 = 0 from
            by_contra fun h => hi (by simpa using (hy 0 0 h).symm)]
          exact zero_mem _
      map_d := fun y => rfl }
  have huv : u ≫ v = 𝟙 pointMod := Mod.Hom.ext (LinearMap.ext fun a : K => by
    show (Matrix.single 0 0 a : M₂) 0 0 = a
    simp)
  let F := Quotient.functor (homotopic baseAlg) ⋙ (quasiIso baseAlg).Q
  have h : F.map u ≫ F.map v = 𝟙 _ := by rw [← F.map_comp, huv, F.map_id]
  refine ModuleSanity.not_iso_zero_point
    ⟨⟨F.map u ≫ e.hom, e.inv ≫ F.map v, ?_, zeroObj_unique _ _⟩⟩
  exact (Category.assoc _ _ _).trans ((congrArg (F.map u ≫ ·) (e.hom_inv_id_assoc _)).trans h)

/-- Non-example. The untwisted restriction is not the restriction twisted by `E₀₁`. -/
theorem not_isDerivedTwistedRestriction_mat :
    ¬ IsDerivedTwistedRestriction scalarHom isTwist_mat.1 (restrictDerived scalarHom) := by
  rintro ⟨θ, hθ⟩
  obtain ⟨θ', hθ'⟩ := isDerivedTwistedRestriction_mat
  exact restrictDerived_mat_ne_zero
    ⟨(Functor.leftDerivedUnique _ _ θ θ' (quasiIso matAlg)).app (toDerived (Mod.regular matAlg))⟩

instance fact_three : Fact (Nat.Prime 3) :=
  ⟨Nat.prime_three⟩

/-- `f ↦ ∂ f + m x f` on the polynomials over `𝔽₃`. -/
def twistDif (m : ℕ) : MvPolynomial (Fin 1) (ZMod 3) →ₗ[ZMod 3] MvPolynomial (Fin 1) (ZMod 3) :=
  polyDif (ZMod 3) + LinearMap.mulLeft (ZMod 3) (monomial (Finsupp.single 0 1) (m : ZMod 3))

/-- The twisted differential of a monomial. -/
theorem twistDif_monomial (m e : ℕ) (c : ZMod 3) :
    twistDif m (monomial (Finsupp.single 0 e) c) =
      monomial (Finsupp.single 0 (e + 1)) (((e + m : ℕ) : ZMod 3) * c) := by
  rw [twistDif, LinearMap.add_apply, polyDif_monomial, LinearMap.mulLeft_apply, monomial_mul,
    ← Finsupp.single_add, add_comm 1 e, ← map_add]
  congr 1
  push_cast
  ring

/-- Without a twist it is the differential. -/
theorem twistDif_zero : twistDif 0 = polyDif (ZMod 3) := by
  refine LinearMap.ext fun f => ?_
  simp [twistDif]

/-- The homotopy that lowers `x^e` by two steps where `e + m` is a multiple of three. -/
def dropTwo (m : ℕ) : MvPolynomial (Fin 1) (ZMod 3) →ₗ[ZMod 3] MvPolynomial (Fin 1) (ZMod 3) :=
  (basisMonomials (Fin 1) (ZMod 3)).constr (ZMod 3) fun s =>
    if 2 ≤ s 0 ∧ (s 0 + m) % 3 = 0 then monomial (Finsupp.single 0 (s 0 - 2)) 1 else 0

/-- The values of the homotopy on monomials. -/
theorem dropTwo_monomial (m e : ℕ) (c : ZMod 3) :
    dropTwo m (monomial (Finsupp.single 0 e) c) =
      if 2 ≤ e ∧ (e + m) % 3 = 0 then monomial (Finsupp.single 0 (e - 2)) c else 0 := by
  rw [show monomial (Finsupp.single 0 e) c =
      c • (basisMonomials (Fin 1) (ZMod 3)) (Finsupp.single 0 e) by simp [smul_monomial],
    map_smul, dropTwo, Basis.constr_basis]
  split_ifs with h1 h2 h2 <;> simp_all [smul_monomial]

/-- The homotopy sum of `dropTwo` is `-1` off the short strings. -/
theorem sum_dropTwo (m e : ℕ) (c : ZMod 3) :
    dropTwo m (twistDif m (twistDif m (monomial (Finsupp.single 0 e) c))) +
        twistDif m (dropTwo m (twistDif m (monomial (Finsupp.single 0 e) c))) +
          twistDif m (twistDif m (dropTwo m (monomial (Finsupp.single 0 e) c))) =
      (if ((e + m) % 3 = 0 ∧ e < 2) ∨ ((e + m) % 3 = 2 ∧ e = 0) then 0
        else -monomial (Finsupp.single 0 e) c) := by
  have cast : ∀ n r : ℕ, n % 3 = r → ((n : ℕ) : ZMod 3) = (r : ZMod 3) := fun n r h => by
    rw [← h, ZMod.natCast_mod]
  simp only [twistDif_monomial, dropTwo_monomial]
  rcases (show (e + m) % 3 = 0 ∨ (e + m) % 3 = 1 ∨ (e + m) % 3 = 2 by omega) with h | h | h
  · have h1 : (e + 1 + m) % 3 = 1 := by omega
    have h2 : (e + 1 + 1 + m) % 3 = 2 := by omega
    simp only [h, h1, h2, cast _ _ h, Nat.cast_zero, zero_mul, mul_zero, map_zero]
    rcases lt_or_ge e 2 with he | he
    · simp [he, he.not_ge]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
      have h3 : (d + m) % 3 = 1 := by omega
      have h4 : (d + 1 + m) % 3 = 2 := by omega
      simp [twistDif_monomial, cast _ _ h3, cast _ _ h4, ← map_neg, -Finsupp.single_add]
      congr 1
      rw [show (2 : ZMod 3) = -1 from rfl]
      ring
  · have h1 : (e + 1 + m) % 3 = 2 := by omega
    have h2 : (e + 1 + 1 + m) % 3 = 0 := by omega
    simp [h, h1, h2, cast _ _ h, cast _ _ h1, ← map_neg, -Finsupp.single_add]
    congr 1
    rw [show (2 : ZMod 3) = -1 from rfl]
    ring
  · have h1 : (e + 1 + m) % 3 = 0 := by omega
    have h2 : (e + 1 + 1 + m) % 3 = 1 := by omega
    simp only [h, h1, h2, cast _ _ h, cast _ _ h1, Nat.cast_zero, zero_mul, map_zero]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
      have h3 : (d + m) % 3 = 1 := by omega
      simp [twistDif_monomial, cast _ _ h3, ← map_neg, -Finsupp.single_add]
      congr 1
      rw [show (2 : ZMod 3) = -1 from rfl]
      ring

/-- The polynomials over `𝔽₃`. -/
abbrev poly3 : Alg (ZMod 3) 3 2 := polyAlg 3

/-- The scalars as constant polynomials. -/
def constHom : AlgHom threeAlg poly3 where
  toNonUnitalAlgHom := (Algebra.ofId (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3))).toNonUnitalAlgHom
  map_mem i b hb := by
    change (C (b : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3)) ∈ polyGrading (ZMod 3) i
    rcases eq_or_ne i 0 with rfl | hi
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_C _ _)
    · rw [show (b : ZMod 3) = 0 from mem_threeGrading.1 hb hi, map_zero]
      exact zero_mem _
  map_d b := by
    change (Algebra.ofId (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3))) (0 : ZMod 3) =
      polyDif (ZMod 3) (C (b : ZMod 3))
    rw [map_zero, ← monomial_zero', show (0 : Fin 1 →₀ ℕ) = Finsupp.single 0 0 by simp,
      polyDif_monomial, Nat.cast_zero, zero_mul, map_zero]

/-- Every natural multiple of `x` twists the scalars in the polynomials. -/
theorem isTwist_constHom (m : ℕ) :
    IsTwist constHom
      (monomial (Finsupp.single 0 1) (m : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3)) :=
  .of_pow_apply_one (map_one (Algebra.ofId (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3))))
    (isTwist_poly 3 m).mem
    (fun b => (Algebra.commutes (b : ZMod 3) _).symm)
    (isTwist_poly 3 m).pow_apply_one

/-- The one-vector frame of the polynomials. -/
abbrev constFrame : MatrixFrame poly3 where
  U := ZMod 3
  ι := Unit
  basis := Basis.singleton Unit (ZMod 3)
  deg _ := 0
  dU := 0
  dU_mem _ := by simp
  dU_pow := zero_pow three_ne_zero
  j := (Algebra.ofId (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3))).comp
    PComplex.IsUnitsModule.exists_self_algHom.choose
  j_mem i l := by
    rw [sub_self, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ poly3.isPDGAlgebra.graded.one_mem
  j_d e := by
    have h1 : poly3.d 1 = 0 := by simpa using poly3.isPDGAlgebra.leibniz 1 1
    rw [AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul]
    refine (congrArg _ h1).trans ((smul_zero _).trans ?_)
    simp

/-- The regular module generates for the one-vector frame. -/
abbrev constGenerator : MatrixFrame.Generator constFrame where
  P := Mod.regular poly3
  u := Algebra.linearMap (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3))
  u_mem l := by
    change algebraMap (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3)) (Basis.singleton Unit (ZMod 3) l) ∈
      polyGrading (ZMod 3) 0
    rw [Basis.singleton_apply, map_one]
    exact poly3.isPDGAlgebra.graded.one_mem
  u_d w := by
    have h1 : poly3.d 1 = 0 := by simpa using poly3.isPDGAlgebra.leibniz 1 1
    change poly3.d (algebraMap (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3)) w) =
      algebraMap (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3)) 0
    rw [map_zero, Algebra.algebraMap_eq_smul_one]
    exact (map_smul poly3.d w 1).trans ((congrArg _ h1).trans (smul_zero _))
  i₀ := ()
  C := ⊤
  units :=
    { equivariant := fun f (w : ZMod 3) => by
        change C (f w) = C (PComplex.IsUnitsModule.exists_self_algHom.choose f) * C w
        rw [PComplex.IsUnitsModule.exists_self_algHom.choose_spec, ← map_mul]
        congr 1
        conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
      generated := fun (x : MvPolynomial (Fin 1) (ZMod 3)) => ⟨x, by
        change x * C ((Basis.singleton Unit (ZMod 3)) ()) = x
        rw [Basis.singleton_apply, map_one, mul_one]⟩
      faithful := fun (a a' : MvPolynomial (Fin 1) (ZMod 3)) h => by
        have h' := LinearMap.congr_fun h (1 : MvPolynomial (Fin 1) (ZMod 3))
        exact (mul_one a).symm.trans (h'.trans (mul_one a'))
      central := fun c _ a => mul_comm (c : MvPolynomial (Fin 1) (ZMod 3)) a
      rankOne := fun (x : MvPolynomial (Fin 1) (ZMod 3)) => by
        refine ⟨x, Submodule.mem_top, ?_⟩
        change C (PComplex.IsUnitsModule.exists_self_algHom.choose _) * x =
          x * C ((Basis.singleton Unit (ZMod 3)) ())
        rw [PComplex.IsUnitsModule.exists_self_algHom.choose_spec]
        simp [mul_comm] }

/-- The sum of `dropTwo` in the form of a homotopy. -/
theorem sum_range_dropTwo (m : ℕ) (f : MvPolynomial (Fin 1) (ZMod 3)) :
    (∑ i ∈ Finset.range 3, (twistDif m ^ i) (dropTwo m ((twistDif m ^ (3 - 1 - i)) f))) =
      dropTwo m (twistDif m (twistDif m f)) + twistDif m (dropTwo m (twistDif m f)) +
        twistDif m (twistDif m (dropTwo m f)) := by
  simp [Finset.sum_range_succ, pow_two, Module.End.mul_apply]

/-- A polynomial in one variable is a sum of monomials. -/
theorem eq_monomial_single (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) := by
  exact Finsupp.unique_single s

/-- The scalars are homotopy equivalent to the polynomials. -/
theorem sum_dropTwo_zero (f : MvPolynomial (Fin 1) (ZMod 3)) :
    (∑ i ∈ Finset.range 3, (twistDif 0 ^ i) (dropTwo 0 ((twistDif 0 ^ (3 - 1 - i)) f))) =
      C (constantCoeff f) - f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨e, rfl⟩ : ∃ e, s = Finsupp.single 0 e := ⟨s 0, eq_monomial_single s⟩
    rw [sum_range_dropTwo, sum_dropTwo]
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp
    · rw [if_neg (by omega), constantCoeff_monomial, if_neg (by simp; omega), map_zero, zero_sub]
  | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, hp, hq]; abel

/-- Twisted once, every string has length three. -/
theorem sum_dropTwo_one (f : MvPolynomial (Fin 1) (ZMod 3)) :
    (∑ i ∈ Finset.range 3, (twistDif 1 ^ i) (dropTwo 1 ((twistDif 1 ^ (3 - 1 - i)) f))) = -f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [eq_monomial_single s, sum_range_dropTwo, sum_dropTwo, if_neg (by omega)]
  | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, hp, hq]; abel

/-- `dropTwo` lowers degrees by four. -/
theorem dropTwo_mem (m : ℕ) {i : ℤ} {f : MvPolynomial (Fin 1) (ZMod 3)}
    (hf : f ∈ polyGrading (ZMod 3) i) : dropTwo m f ∈ polyGrading (ZMod 3) (i - 4) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hw : Finsupp.weight (fun _ : Fin 1 => (2 : ℤ)) s = i :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).1 hf (mem_support_iff.1 hs)
  generalize coeff s f = c
  obtain ⟨e, rfl⟩ : ∃ e, s = Finsupp.single 0 e := ⟨s 0, eq_monomial_single s⟩
  rw [dropTwo_monomial]
  split_ifs with h
  · refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ ?_)
    simp [Finsupp.weight_single, -Finsupp.single_tsub] at hw ⊢
    omega
  · exact zero_mem _

/-- A differential has no constant term. -/
theorem polyDif_constantCoeff (f : MvPolynomial (Fin 1) (ZMod 3)) :
    constantCoeff (polyDif (ZMod 3) f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c => rw [eq_monomial_single s, polyDif_monomial, constantCoeff_monomial, if_neg (by simp)]
  | add p q hp hq => simp [hp, hq]

/-- The value at `1` of an equivariant map, as a polynomial. -/
def evalOne : constFrame.maps (Mod.regular poly3) ≃ₗ[ZMod 3] MvPolynomial (Fin 1) (ZMod 3) where
  toFun f := f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨LinearMap.toSpanSingleton (ZMod 3) _ x, fun e (w : ZMod 3) => by
    change e w • x = C (PComplex.IsUnitsModule.exists_self_algHom.choose e) * (w • x)
    rw [PComplex.IsUnitsModule.exists_self_algHom.choose_spec, smul_eq_C_mul, smul_eq_C_mul,
      ← mul_assoc, ← map_mul]
    congr 2
    conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]⟩
  left_inv f := Subtype.ext (LinearMap.ext_ring (one_smul (ZMod 3) _))
  right_inv x := one_smul (ZMod 3) x

/-- `evalOne` is a map of complexes. -/
theorem evalOne_d_pow (i : ℕ) (f : constFrame.maps (Mod.regular poly3)) :
    evalOne ((constFrame.mapsD (Mod.regular poly3) ^ i) f) = (twistDif 0 ^ i) (evalOne f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih, twistDif_zero]
    generalize (constFrame.mapsD (Mod.regular poly3) ^ i) f = g
    change (show MvPolynomial (Fin 1) (ZMod 3) from polyDif (ZMod 3) (g.1 1)) -
      (show MvPolynomial (Fin 1) (ZMod 3) from g.1 0) = polyDif (ZMod 3) (g.1 1)
    rw [map_zero g.1]
    exact sub_zero _

/-- The generator is unital. -/
theorem isUnital_constGenerator : constGenerator.IsUnital := by
  refine ⟨(lcoeff (ZMod 3) (0 : Fin 1 →₀ ℕ)).comp evalOne.toLinearMap, fun n hn f hf => ?_,
    fun f => ?_, ?_, evalOne.symm.toLinearMap.comp ((dropTwo 0).comp evalOne.toLinearMap),
    fun i f hf => ?_, fun f => evalOne.injective ?_⟩
  · have h := (constFrame.mem_mapsGrading _).1 hf ()
    rw [Basis.singleton_apply, zero_add] at h
    by_contra hne
    have := (mem_weightedHomogeneousSubmodule _ _ _ _).1 h hne
    exact hn (by simpa using this.symm)
  · have h := evalOne_d_pow 1 f
    rw [pow_one, pow_one, twistDif_zero] at h
    change coeff 0 (evalOne (constFrame.mapsD _ f)) = 0
    rw [h, ← constantCoeff_eq, polyDif_constantCoeff]
  · change coeff 0 (C (1 : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3)) = 1
    simp
  · refine (constFrame.mem_mapsGrading _).2 fun l => ?_
    have h := (constFrame.mem_mapsGrading _).1 hf ()
    rw [Basis.singleton_apply, zero_add] at h
    have h' := dropTwo_mem 0 h
    change (Basis.singleton Unit (ZMod 3)) l • dropTwo 0 (f.1 1) ∈ _
    rw [Basis.singleton_apply, one_smul, zero_add]
    exact h'
  · rw [map_sub, map_smul, LinearMap.sum_apply, map_sum]
    refine Eq.trans ?_ ((sum_dropTwo_zero (evalOne f)).symm.trans ?_)
    · change coeff 0 (evalOne f) • (C (1 : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3)) - _ = _
      rw [map_one, ← C_eq_smul_one]
      rfl
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      refine Eq.trans ?_ (evalOne_d_pow _ _).symm
      rw [LinearEquiv.apply_symm_apply]
      refine congrArg _ (congrArg _ (Eq.trans ?_ (evalOne_d_pow _ _).symm))
      rw [show 3 - 1 - (3 - 1 - i) = i by have := Finset.mem_range.1 hi; omega]

/-- Twisted by `x` the regular module is contractible. -/
theorem isNullHomotopic_twist_one :
    IsNullHomotopic (ZMod 3) (M := (Mod.regular poly3).twistedRestrict constHom _ (isTwist_constHom 1))
      (N := (Mod.regular poly3).twistedRestrict constHom _ (isTwist_constHom 1)) fun m => m := by
  refine ⟨-dropTwo 1, fun i (f : MvPolynomial (Fin 1) (ZMod 3)) (hf : f ∈ polyGrading (ZMod 3) i) => ?_,
    fun (f : MvPolynomial (Fin 1) (ZMod 3)) => ?_⟩
  · change -dropTwo 1 f ∈ polyGrading (ZMod 3) (i - (((3 : ℕ) : ℤ) - 1) * 2)
    rw [show i - (((3 : ℕ) : ℤ) - 1) * 2 = i - 4 by norm_num]
    exact neg_mem (dropTwo_mem 1 hf)
  have h := sum_dropTwo_one f
  change f = ∑ i ∈ Finset.range 3, (twistDif 1 ^ i) (-dropTwo 1 ((twistDif 1 ^ (3 - 1 - i)) f))
  simp only [map_neg, Finset.sum_neg_distrib, h, neg_neg]

/-- The trivial module of the polynomials: `𝔽₃` in degree zero, on which `x` acts as zero. -/
abbrev trivialMod : Mod poly3 where
  carrier := ZMod 3
  isModule := _root_.Module.compHom (ZMod 3)
    (constantCoeff : MvPolynomial (Fin 1) (ZMod 3) →+* ZMod 3)
  isModuleBase := inferInstanceAs (_root_.Module (ZMod 3) (ZMod 3))
  isScalarTower := letI : _root_.Module (MvPolynomial (Fin 1) (ZMod 3)) (ZMod 3) :=
      _root_.Module.compHom (ZMod 3) (constantCoeff : MvPolynomial (Fin 1) (ZMod 3) →+* ZMod 3)
    ⟨fun r (q : MvPolynomial (Fin 1) (ZMod 3)) (x : ZMod 3) => by
      change constantCoeff (r • q) * x = r * (constantCoeff q * x)
      rw [smul_eq_C_mul, map_mul, constantCoeff_C, mul_assoc]⟩
  grading := threeGrading
  d := 0
  isInternal := threeAlg.isPDGAlgebra.isInternal
  smul_mem i j q x hq hx := by
    change constantCoeff (q : MvPolynomial (Fin 1) (ZMod 3)) * (x : ZMod 3) ∈ threeGrading (i + j)
    rw [mem_threeGrading] at hx ⊢
    intro hij
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hx (by simpa using hij), mul_zero]
    · have : constantCoeff (q : MvPolynomial (Fin 1) (ZMod 3)) = 0 := by
        by_contra h
        exact hi (by simpa [constantCoeff_eq] using
          ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hq h).symm)
      rw [this, zero_mul]
  map_mem i m _ := zero_mem _
  leibniz q x := by
    change (0 : ZMod 3) = constantCoeff (polyDif (ZMod 3) q) * x + constantCoeff (q : MvPolynomial (Fin 1) (ZMod 3)) * 0
    rw [polyDif_constantCoeff, zero_mul, mul_zero, add_zero]
  pow_eq_zero := zero_pow three_ne_zero

/-- The constant term as a map to the trivial module. -/
def toTrivial : Mod.regular poly3 ⟶ trivialMod where
  toLinearMap := linearMapOf (M := Mod.regular poly3) (N := trivialMod)
    (fun f => constantCoeff (f : MvPolynomial (Fin 1) (ZMod 3)))
    (fun f g => map_add constantCoeff (f : MvPolynomial (Fin 1) (ZMod 3)) g)
    (fun a f => map_mul constantCoeff (a : MvPolynomial (Fin 1) (ZMod 3)) f)
  map_mem i f hf := mem_threeGrading.2 fun hi => by
    by_contra h
    exact hi (by simpa [constantCoeff_eq] using
      ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hf h).symm)
  map_d f := polyDif_constantCoeff f

/-- The constant term is a quasi-isomorphism: the trivial module is resolved by the regular one. -/
theorem isQuasiIso_toTrivial : IsQuasiIso toTrivial := by
  refine ⟨(Algebra.linearMap (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3))), fun i c hc => ?_,
    fun c => ?_, ?_, IsNullHomotopic.zero.congr fun c => ?_⟩
  · exact constHom.map_mem i c hc
  · exact constHom.map_d c
  · refine ⟨dropTwo 0, fun i (f : MvPolynomial (Fin 1) (ZMod 3)) (hf : f ∈ polyGrading (ZMod 3) i) => ?_,
      fun (f : MvPolynomial (Fin 1) (ZMod 3)) => ?_⟩
    · change dropTwo 0 f ∈ polyGrading (ZMod 3) (i - (((3 : ℕ) : ℤ) - 1) * 2)
      rw [show i - (((3 : ℕ) : ℤ) - 1) * 2 = i - 4 by norm_num]
      exact dropTwo_mem 0 hf
    · have h := sum_dropTwo_zero f
      rw [twistDif_zero] at h
      change C (constantCoeff f) - f = ∑ i ∈ Finset.range 3,
        (polyDif (ZMod 3) ^ i) (dropTwo 0 ((polyDif (ZMod 3) ^ (3 - 1 - i)) f))
      exact h.symm
  · change (0 : ZMod 3) = constantCoeff (C (c : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3)) - c
    exact (sub_eq_zero.2 (constantCoeff_C (Fin 1) (c : ZMod 3))).symm

/-- The field is its ground ring. -/
theorem bijective_threeAlg : Function.Bijective (algebraMap (ZMod 3) threeAlg.carrier) :=
  Function.bijective_id

/-- A derived twisted restriction along the scalars, with its values on induced modules. -/
theorem exists_isDerived_constHom (m : ℕ) :
    ∃ F : DerivedCategory poly3 ⥤ DerivedCategory threeAlg,
      IsDerivedTwistedRestriction constHom (isTwist_constHom m) F ∧
        Nonempty (constGenerator.P.derivedTensor (B := threeAlg) ⋙ F ≅
          (constGenerator.P.twistedRestrict constHom _ (isTwist_constHom m)).derivedTensor) :=
  constGenerator.exists_isDerivedTwistedRestriction bijective_threeAlg isUnital_constGenerator
    (by simp) constHom (isTwist_constHom m)

/-- A contractible factor makes a tensor product zero. -/
theorem isZero_derivedTensor {P : Mod threeAlg}
    (hP : IsNullHomotopic (ZMod 3) (M := P) (N := P) fun m => m) (X : DerivedCategory threeAlg) :
    Limits.IsZero (P.derivedTensor.obj X) := by
  have := Localization.essSurj (derivedQ threeAlg) (quasiIso threeAlg)
  let V : Mod threeAlg := ((derivedQ threeAlg).objPreimage X).as
  have e : toDerived V ≅ X := (derivedQ threeAlg).objObjPreimageIso X
  refine Limits.IsZero.of_iso ?_ (P.derivedTensor.mapIso e.symm ≪≫ P.derivedTensorIso V)
  refine Functor.map_isZero (derivedQ threeAlg) ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  rw [← (toHomotopy threeAlg).map_id, ← Functor.map_zero (toHomotopy threeAlg), functor_map_eq_iff]
  refine Ground.isNullHomotopic bijective_threeAlg ?_
  obtain ⟨h, hdeg, hh⟩ := hP
  refine ⟨h.rTensor V.carrier, fun n x hx => ?_, fun x => ?_⟩
  · exact sub_eq_add_neg n ((((3 : ℕ) : ℤ) - 1) * 2) ▸ MatrixFrame.Generator.rTensor_mem V
      (fun i y hy => sub_eq_add_neg i ((((3 : ℕ) : ℤ) - 1) * 2) ▸ hdeg i y hy) hx
  · have key := LinearMap.congr_fun (PComplex.sum_homotopy_tensor_right P.d P.d V.d
      Nat.prime_three (CharP.cast_eq_zero (ZMod 3) 3) h) x
    rw [show (∑ i ∈ Finset.range 3, (P.d ^ (3 - 1 - i)).comp (h.comp (P.d ^ i))) = LinearMap.id from
      LinearMap.ext fun y => by
        rw [LinearMap.sum_apply, ← Finset.sum_range_reflect]
        refine (Finset.sum_congr rfl fun i hi => ?_).trans (hh y).symm
        simp only [LinearMap.comp_apply]
        rw [show 3 - 1 - (3 - 1 - i) = i by have := Finset.mem_range.1 hi; omega],
      LinearMap.rTensor_id] at key
    refine (sub_zero x).trans (key.trans ((LinearMap.sum_apply _ _ _).trans
      ((Finset.sum_range_reflect _ _).symm.trans (Finset.sum_congr rfl fun i hi => ?_))))
    rw [show 3 - 1 - (3 - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
    rfl

/-- Example. Along the scalars of `𝔽₃[x]` the restriction twisted by `x` kills the free module,
so its derived functor is zero. -/
theorem isDerivedTwistedRestriction_poly_one :
    IsDerivedTwistedRestriction constHom (isTwist_constHom 1)
      ((Functor.const (quasiIso poly3).Localization).obj
        (toDerived ((Mod.regular threeAlg).trunc 0 (Nat.zero_le 3)))) := by
  obtain ⟨F, ⟨θ, hθ⟩, ⟨j⟩⟩ := exists_isDerived_constHom 1
  have := constGenerator.isEquivalence_derivedTensor bijective_threeAlg
    (by simp) isUnital_constGenerator
  have hF : ∀ X, Limits.IsZero (F.obj X) := fun X => by
    refine Limits.IsZero.of_iso (isZero_derivedTensor isNullHomotopic_twist_one
      ((constGenerator.P.derivedTensor (B := threeAlg)).objPreimage X)) ?_
    exact F.mapIso ((constGenerator.P.derivedTensor (B := threeAlg)).objObjPreimageIso X).symm ≪≫
      j.app _
  let Z := (Mod.regular threeAlg).trunc 0 (Nat.zero_le 3)
  have : Subsingleton Z.carrier := inferInstanceAs (Subsingleton (Fin 0 → threeAlg.carrier))
  have hZ : Limits.IsZero (toDerived Z) := isZero_toDerived_of_subsingleton Z
  let G : (quasiIso poly3).Localization ⥤ DerivedCategory threeAlg :=
    (Functor.const _).obj (toDerived Z)
  let e : F ≅ G := NatIso.ofComponents (fun X => (hF X).iso hZ) fun f => (hF _).eq_of_src _ _
  exact ⟨Functor.whiskerLeft _ e.inv ≫ θ,
    (Functor.isLeftDerivedFunctor_iff_of_iso (LF := F) (LF' := G) (α := θ)
      (α' := Functor.whiskerLeft _ e.inv ≫ θ) (quasiIso poly3) e
      (NatTrans.ext (funext fun X => e.hom_inv_id_app_assoc _ (θ.app X)))).1 hθ⟩

/-- A module whose part of degree zero is killed by the homotopy sum is not contractible. -/
theorem not_contractible {M : Mod threeAlg} (u : M.carrier) (hu : u ∈ M.grading 0) (hu0 : u ≠ 0)
    (h2 : M.d (M.d u) = 0) (hlo : ∀ x ∈ M.grading (-4 : ℤ), x = 0)
    (hlo' : ∀ x ∈ M.grading (-2 : ℤ), x = 0) :
    (toHomotopy threeAlg).map (𝟙 M) ≠ (toHomotopy threeAlg).map 0 := by
  rw [Ne, functor_map_eq_iff]
  rintro ⟨h, hdeg, hh⟩
  refine hu0 ((sub_zero u).symm.trans ((hh u).trans ?_))
  have a : h u = 0 := hlo _ (by simpa using hdeg 0 u hu)
  have b : h (M.d u) = 0 := hlo' _ (by simpa using hdeg _ _ (M.map_mem 0 u hu))
  simp [Finset.sum_range_succ, pow_two, Module.End.mul_apply, a, b, h2]

/-- A polynomial of negative degree is zero. -/
theorem poly_eq_zero_of_neg {i : ℤ} (hi : i < 0) {f : MvPolynomial (Fin 1) (ZMod 3)}
    (hf : f ∈ polyGrading (ZMod 3) i) : f = 0 := by
  ext s
  by_contra h
  have hw : Finsupp.weight (fun _ : Fin 1 => (2 : ℤ)) s = i :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).1 hf (by simpa using h)
  rw [eq_monomial_single s] at hw
  simp [Finsupp.weight_single] at hw
  omega

/-- Example. Along the scalars of `𝔽₃[x]` the derived functor of the restriction twisted by `2 x`
takes the free module to its twisted restriction, which is not zero; the trivial module, being
quasi-isomorphic to the free one, goes to the same, and not to its own twisted restriction. -/
theorem isDerivedTwistedRestriction_poly_two :
    ∃ F : DerivedCategory poly3 ⥤ DerivedCategory threeAlg,
      IsDerivedTwistedRestriction constHom (isTwist_constHom 2) F ∧
      Nonempty (F.obj (toDerived (Mod.regular poly3)) ≅
        toDerived ((Mod.regular poly3).twistedRestrict constHom _ (isTwist_constHom 2))) ∧
      ¬ Limits.IsZero (F.obj (toDerived (Mod.regular poly3))) ∧
      ¬ Nonempty (F.obj (toDerived trivialMod) ≅
        toDerived (trivialMod.twistedRestrict constHom _ (isTwist_constHom 2))) := by
  obtain ⟨F, hF, ⟨j⟩⟩ := exists_isDerived_constHom 2
  let X₂ := (Mod.regular poly3).twistedRestrict constHom _ (isTwist_constHom 2)
  obtain ⟨r⟩ := (Mod.regular poly3).nonempty_tensorMod_regular_iso bijective_threeAlg
  obtain ⟨r'⟩ := X₂.nonempty_tensorMod_regular_iso bijective_threeAlg
  let e : F.obj (toDerived (Mod.regular poly3)) ≅ toDerived X₂ :=
    F.mapIso (((Mod.regular poly3).derivedTensorIso (Mod.regular threeAlg)) ≪≫ toDerivedIso r).symm ≪≫
      j.app _ ≪≫ X₂.derivedTensorIso _ ≪≫ toDerivedIso r'
  have q : Nonempty (toDerived (Mod.regular poly3) ≅ toDerived trivialMod) := by
    have : IsIso ((derivedQ poly3).map ((toHomotopy poly3).map toTrivial)) :=
      Localization.inverts (derivedQ poly3) (quasiIso poly3) _ ⟨_, isQuasiIso_toTrivial, rfl⟩
    exact ⟨@asIso _ _ _ _ _ this⟩
  have h2 : ∀ u : X₂.carrier, u = (1 : MvPolynomial (Fin 1) (ZMod 3)) → X₂.d (X₂.d u) = 0 := by
    rintro _ rfl
    change twistDif 2 (twistDif 2 (1 : MvPolynomial (Fin 1) (ZMod 3))) = 0
    rw [← C_1, ← monomial_zero', show (0 : Fin 1 →₀ ℕ) = Finsupp.single 0 0 by simp,
      twistDif_monomial, twistDif_monomial, ← map_zero (monomial (Finsupp.single (0 : Fin 1) (0 + 1 + 1)))]
    rfl
  refine ⟨F, hF, ⟨e⟩, fun hz => ?_, fun ⟨t⟩ => ?_⟩
  · have := Ground.isEquivalence_derivedQ bijective_threeAlg
    have h0 := (Limits.IsZero.iff_id_eq_zero _).1 (hz.of_iso e.symm)
    have h1 : (toHomotopy threeAlg).map (𝟙 X₂) = (toHomotopy threeAlg).map 0 := by
      refine (derivedQ threeAlg).map_injective ?_
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Functor.map_zero,
        Functor.map_zero]
      exact h0
    exact not_contractible (M := X₂)
      (show X₂.carrier from (1 : MvPolynomial (Fin 1) (ZMod 3)))
      poly3.isPDGAlgebra.graded.one_mem (one_ne_zero (α := MvPolynomial (Fin 1) (ZMod 3))) (h2 _ rfl)
      (fun x hx => poly_eq_zero_of_neg (by norm_num) hx)
      (fun x hx => poly_eq_zero_of_neg (by norm_num) hx) h1
  · let T := trivialMod.twistedRestrict constHom _ (isTwist_constHom 2)
    obtain ⟨i⟩ := Ground.nonempty_iso_of_toDerived_iso bijective_threeAlg
      (e.symm ≪≫ F.mapIso q.some ≪≫ t)
    obtain ⟨g, hg⟩ := (toHomotopy threeAlg).map_surjective i.inv
    obtain ⟨f, hf⟩ := (toHomotopy threeAlg).map_surjective i.hom
    have hd : ∀ x : T.carrier, T.d x = 0 := fun x => by
      change (0 : ZMod 3) + constantCoeff (monomial (Finsupp.single (0 : Fin 1) 1) (2 : ZMod 3)) *
        (show ZMod 3 from x) = 0
      rw [constantCoeff_monomial, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_mul, add_zero]
    have hg0 : ∀ x : T.carrier, g.toLinearMap x = 0 := fun x => by
      have hx : x ∈ T.grading 0 := mem_threeGrading.2 fun h => absurd rfl h
      have h0 : X₂.d (g.toLinearMap x) = 0 := by rw [← g.map_d, hd, map_zero]
      have hgx : (show MvPolynomial (Fin 1) (ZMod 3) from g.toLinearMap x) ∈
        polyGrading (ZMod 3) 0 := g.map_mem 0 x hx
      obtain ⟨c, hc⟩ : ∃ c, (show MvPolynomial (Fin 1) (ZMod 3) from g.toLinearMap x) = C c := by
        refine ⟨coeff 0 (show MvPolynomial (Fin 1) (ZMod 3) from g.toLinearMap x), ?_⟩
        ext s
        rw [coeff_C]
        split_ifs with hs
        · rw [hs]
        · by_contra h
          have hw := (mem_weightedHomogeneousSubmodule _ _ _ _).1 hgx h
          refine hs (Eq.symm ?_)
          rw [eq_monomial_single s] at hw ⊢
          simp [Finsupp.weight_single] at hw ⊢
          omega
      change twistDif 2 (show MvPolynomial (Fin 1) (ZMod 3) from g.toLinearMap x) = 0 at h0
      rw [hc, ← monomial_zero', show (0 : Fin 1 →₀ ℕ) = Finsupp.single 0 0 by simp,
        twistDif_monomial, monomial_eq_zero] at h0
      have key : ∀ a : ZMod 3, ((0 + 2 : ℕ) : ZMod 3) * a = 0 → a = 0 := by decide
      have : c = 0 := key c h0
      change (show MvPolynomial (Fin 1) (ZMod 3) from g.toLinearMap x) = 0
      rw [hc, this, map_zero]
    have hg0' : g = 0 := Mod.hom_ext hg0
    have h0 : (toHomotopy threeAlg).map (𝟙 T) = (toHomotopy threeAlg).map 0 := by
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact i.inv_hom_id.symm.trans ((congrArg (· ≫ i.hom)
        (hg.symm.trans ((congrArg _ hg0').trans (Functor.map_zero _ _ _)))).trans Limits.zero_comp)
    exact not_contractible (M := T) (show T.carrier from (1 : ZMod 3))
      (mem_threeGrading.2 fun h => absurd rfl h)
      (one_ne_zero (α := ZMod 3)) ((congrArg T.d (hd _)).trans (map_zero _))
      (fun x hx => mem_threeGrading.1 hx (by norm_num))
      (fun x hx => mem_threeGrading.1 hx (by norm_num)) h0

/-- Value. Along the corner the restriction of the matrices is their first row. -/
theorem mem_cut_corner (y : M₂) :
    y ∈ (Mod.regular matAlg).cut cornerHom ↔ y 1 0 = 0 ∧ y 1 1 = 0 := by
  show (Matrix.single 0 0 1 : M₂) * y = y ↔ _
  constructor
  · intro h
    exact ⟨by simpa using (congrArg (fun m : M₂ => m 1 0) h).symm,
      by simpa using (congrArg (fun m : M₂ => m 1 1) h).symm⟩
  · rintro ⟨h0, h1⟩
    ext r s
    fin_cases r <;> fin_cases s <;> simp [h0, h1]

/-- Non-example. Twisted by `x` the trivial module is not zero, though the derived functor takes it
to zero: that functor is resolved from the left, by the free module, which the twist contracts. -/
theorem twistedRestrict_trivial_ne_zero :
    (toHomotopy threeAlg).map
        (𝟙 (trivialMod.twistedRestrict constHom _ (isTwist_constHom 1))) ≠
      (toHomotopy threeAlg).map 0 := by
  have hd : ∀ x : (trivialMod.twistedRestrict constHom _ (isTwist_constHom 1)).carrier,
      (trivialMod.twistedRestrict constHom _ (isTwist_constHom 1)).d x = 0 := fun x => by
    change (0 : ZMod 3) + constantCoeff (monomial (Finsupp.single (0 : Fin 1) 1) ((1 : ℕ) : ZMod 3)) *
      (show ZMod 3 from x) = 0
    rw [constantCoeff_monomial, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_mul, add_zero]
  exact not_contractible (show ZMod 3 from 1) (mem_threeGrading.2 fun h => absurd rfl h)
    (one_ne_zero (α := ZMod 3)) ((congrArg _ (hd _)).trans (map_zero _))
    (fun x hx => mem_threeGrading.1 hx (by norm_num))
    (fun x hx => mem_threeGrading.1 hx (by norm_num))

section NilHeckeStrands

open NilHecke
open scoped TensorProduct

universe v

variable (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Example. The source's twist: along `NH_n ⊗ NH_m → NH_{n+m}`, two blocks side by side,
`m (x_0 + ⋯ + x_{n-1})` twists. -/
theorem exists_isTwist_nilHecke (n m : ℕ) :
    ∃ ι : AlgHom (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m)) (dotSquareAlg k p (n + m)),
      (∀ (a : StrandAlgebra k n) (b : StrandAlgebra k m), ι.toNonUnitalAlgHom (a ⊗ₜ[k] b) =
        strandShift k n (n + m) 0 (by omega) a * strandShift k m (n + m) n le_rfl b) ∧
      IsTwist ι (∑ i : Fin (n + m), (if (i : ℕ) < n then (m : k) else 0) • dot k i) := by
  obtain ⟨ι, hι⟩ := exists_blockHom (k := k) (p := p) (n := n) (m := m) (N := n + m) (o := 0)
    (o' := n) (by omega) le_rfl (.inl (by omega))
  exact ⟨ι, hι, isTwist_blockHom k p hι (.inl (by omega)) (.inr le_rfl) m⟩

/-- Example. For two strands the source's twist is `x_0`. -/
theorem exists_isTwist_two :
    ∃ ι : AlgHom (Alg.tensor (dotSquareAlg k p 1) (dotSquareAlg k p 1)) (dotSquareAlg k p 2),
      IsTwist ι (dot k (0 : Fin 2) : StrandAlgebra k 2) := by
  obtain ⟨ι, -, h⟩ := exists_isTwist_nilHecke k p 1 1
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, lt_self_iff_false,
    zero_lt_one, if_true, if_false, Nat.cast_one, one_smul, zero_smul, add_zero] at h
  exact ⟨ι, h⟩

variable {k p}
variable (ι : AlgHom (Alg.tensor (dotSquareAlg k p 1) (dotSquareAlg k p 1)) (dotSquareAlg k p 2))
  (hc : IsTwist ι (dot k (0 : Fin 2) : StrandAlgebra k 2))

/-- Value. The source's formula for the differential of the crossing in the twisted bimodule of
`NH_1 ⊗ NH_1 → NH_2`: it is `-δ x_1`. -/
theorem twistedBimoduleTensor_crossing :
    ((PDG.twistedBimoduleTensor ι hc).obj (Mod.regular (dotSquareAlg k p 2))).d
        (show StrandAlgebra k 2 from crossing k 0) =
      (show StrandAlgebra k 2 from -(crossing k 0 * dot k 1)) := by
  show dotSquareD k p 2 (crossing k 0) + dot k 0 * crossing k 0 = _
  rw [dotSquareD_crossing, show leftStrand (0 : Fin (2 - 1)) = 0 from rfl,
    show rightStrand (0 : Fin (2 - 1)) = 1 from rfl, sub_add_eq_add_sub, neg_add_cancel, zero_sub]

/-- Value. The source's remark: multiplying by `x_0` carries the twisted bimodule of two strands
into `NH_2` with its own differential. -/
theorem twistedBimoduleTensor_dot_mul (a : StrandAlgebra k 2) :
    dot k 0 * (show StrandAlgebra k 2 from
        ((PDG.twistedBimoduleTensor ι hc).obj (Mod.regular (dotSquareAlg k p 2))).d
          (show StrandAlgebra k 2 from a)) =
      dotSquareD k p 2 (dot k 0 * a) := by
  show dot k 0 * (dotSquareD k p 2 a + dot k 0 * a) = _
  rw [(dotSquareAlg k p 2).isPDGAlgebra.leibniz, dotSquareD_dot, pow_two, mul_add, mul_assoc,
    add_comm]

variable (k p)

/-- Give-back. The source's functor: below `p` strands there is a derived twisted restriction from
`NH_{n+m}` to `NH_n ⊗ NH_m`, and it takes `P⁺_{n+m}` to `P⁺_n ⊠ P⁺_m` lowered by `n m`. -/
theorem exists_isDerivedTwistedRestriction_nilHecke (n m : ℕ) (h : n + m < p) :
    ∃ (ι : AlgHom (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
        (dotSquareAlg k p (n + m)))
      (hc : IsTwist ι (∑ i : Fin (n + m), (if (i : ℕ) < n then (m : k) else 0) • dot k i))
      (F : DerivedCategory (dotSquareAlg k p (n + m)) ⥤
        DerivedCategory (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))),
      IsDerivedTwistedRestriction ι hc F ∧
        Nonempty (F.obj (toDerived (balancedPoly k p (n + m))) ≅
          toDerived (((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ)))) := by
  obtain ⟨ι, hι, hc⟩ := exists_isTwist_nilHecke k p n m
  obtain ⟨F, hF, ⟨j⟩⟩ := HasBalancedGenerator.exists_twistedRestrict
    (exists_balancedFrame k p (SmallQuantumRing.q p) h) ι hc
    (nonempty_twistedRestrict_iso_box_left ι hι (sum_ite_smul_dot _ m) _)
  let P := balancedPoly k p (n + m)
  let Q := ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ))
  let V := Mod.regular (Ground.alg k p 2)
  obtain ⟨r⟩ := P.nonempty_tensorMod_regular_iso (Ground.bijective_algebraMap k p 2)
  obtain ⟨r'⟩ := Q.nonempty_tensorMod_regular_iso (Ground.bijective_algebraMap k p 2)
  exact ⟨ι, hc, F, hF, ⟨F.mapIso (toDerivedIso r.symm ≪≫ (P.derivedTensorIso V).symm) ≪≫
    j.app (toDerived V) ≪≫ Q.derivedTensorIso V ≪≫ toDerivedIso r'⟩⟩

end NilHeckeStrands

end RestrictSanity

end PDG

end
