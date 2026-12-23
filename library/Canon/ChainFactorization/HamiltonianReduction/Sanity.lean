/-
Tests for the quantum Hamiltonian reduction of the moduli algebra.
-/
import Canon.ChainFactorization.HamiltonianReduction
import Canon.ChainFactorization.ModuliAlgebra.Sanity
import Canon.Lemmas.ChainFactorization.CharacterVariety.SLTwoMoment
import Canon.Lemmas.ChainFactorization.CharacterVariety.SLTwoPoint
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusMomentMap
import Canon.Lemmas.ChainFactorization.CharacterVariety.TrivialBraiding
import Canon.Lemmas.FurtherNotions.MomentIdeal.MomentMap
import Canon.Lemmas.FurtherNotions.MomentIdeal.Points
import Canon.Lemmas.FurtherNotions.MomentIdeal.Reduction
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.TwistSLTwo

/-!
# Tests for the quantum Hamiltonian reduction

* For every group, unit `q` and genus the moment ideal is `A μ_q (ker ε)` for the quantum moment map
  `μ_q` of the coend algebra `O_q(G)`, and a map of algebras kills it exactly when it sends the
  boundary matrices to `1`; on objects of `Rep(G)` its generators are central.
* The quantised character variety is the quantum Hamiltonian reduction of the moduli algebra in the
  sense of algebras in the braided category `Rep_q(G)`.
* For `SL₂` at `q = 1` the points of the moment ideal are the tuples of matrices whose product of
  commutators is `1`; the ideal is neither zero nor everything.
* For `SL₂` at a root of unity with `q² ≠ 1` the moment ideal is not two-sided.
* The invariant classes are exactly the equivariant endomorphisms of the quotient module,
  `[a] [b] = [a b]`, and a class is invariant when one of its elements is invariant modulo the ideal.
* In the quantised character variety the boundary is trivial, and the quantum traces of the loops
  are elements.
* For `SL₂` the quantised character variety is not zero at any root of unity.  At `q = 1` it is
  commutative, the representations of the fundamental group are points, where the traces of the
  loops have their values, and the class of an entry of a loop is not invariant.
* For a torus the moment ideal is zero, and for `GL₁` the quantised character variety of the
  surface of genus one is not commutative.
-/

noncomputable section

namespace ChainFactorization.HamiltonianReductionTests

open CategoryTheory TensorProduct QuantumGroup Coalgebra

section General

variable {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]
  (act : Bialgebra.ModuleAlgebra k H A) {J : Ideal A}

/-- Modulo a stable left ideal, `x ↦ x a` is an endomorphism of the module that commutes with the
action exactly when `a` is invariant modulo `J` and `J a ⊆ J`. -/
theorem exists_equivariant_endomorphism_iff (hJ : ∀ h, ∀ i ∈ J, act.act h i ∈ J) (a : A) :
    (∃ f : (A ⧸ J) →ₗ[A] A ⧸ J, f (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a ∧
        ∀ h x y, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk y →
          f (Submodule.Quotient.mk (act.act h x)) = Submodule.Quotient.mk (act.act h y)) ↔
      (∀ h, act.act h a - Coalgebra.counit (R := k) h • a ∈ J) ∧ ∀ i ∈ J, i * a ∈ J := by
  have smul_one : ∀ x : A, x • (Submodule.Quotient.mk 1 : A ⧸ J) = Submodule.Quotient.mk x :=
    fun x => by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine ⟨fun ⟨f, hf, he⟩ => ⟨fun h => ?_, fun i hi => ?_⟩, fun ha => ?_⟩
  · have := he h 1 a hf
    rw [act.act_one, ← smul_one (Coalgebra.counit h • 1), map_smul, hf,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_mul_assoc, one_mul] at this
    exact (Submodule.Quotient.eq J).1 this.symm
  · have := congrArg f (smul_one i)
    rw [map_smul, hf, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      (Submodule.Quotient.mk_eq_zero J).2 hi, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero J).1 this
  · obtain ⟨hinv, hmul⟩ := ha
    refine ⟨Submodule.mapQ J J (LinearMap.toSpanSingleton A A a) hmul,
      (Submodule.mapQ_apply _ _ _ 1).trans (congrArg _ (one_mul a)),
      fun h x y hxy => (Submodule.mapQ_apply _ _ _ _).trans ?_⟩
    replace hxy := (Submodule.Quotient.eq J).1 ((Submodule.mapQ_apply _ _ _ x).symm.trans hxy)
    rw [Submodule.Quotient.eq]
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxy ⊢
    let r := ℛ k h
    have key : act.act h x * a - act.act h (x * a) ∈ J := by
      have e : act.act h x * a = ∑ i ∈ r.index,
          act.act (r.left i) x * (Coalgebra.counit (R := k) (r.right i) • a) := by
        have hh : ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i = h := by
          have := congr(TensorProduct.rid k H $(Coalgebra.sum_tmul_counit_eq (R := k) r))
          simpa [-Coalgebra.sum_tmul_counit_eq, map_sum] using this
        conv_lhs => rw [← hh, map_sum, LinearMap.sum_apply]
        simp [Finset.sum_mul]
      rw [e, act.act_mul, ← r.eq]
      simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
        LinearMap.mul'_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (neg_sub (act.act (r.right i) a) _ ▸
        J.neg_mem (hinv (r.right i)))
    have := add_mem key (hJ h _ hxy)
    rwa [map_sub, sub_add_sub_cancel] at this

end General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (g : ℕ)

/-- **A class is invariant exactly when one of its elements is invariant modulo the ideal.** -/
theorem mem_invariantsModulo_iff_exists (x : moduliAlgebra D g ⧸ momentIdeal D g) :
    x ∈ invariantsModulo D g ↔ ∃ a, Submodule.Quotient.mk a = x ∧
      ∀ h, (moduliAlgebra.action D g).act h a - Coalgebra.counit (R := ℂ) h • a ∈
        momentIdeal D g := by
  refine ⟨fun hx => ?_, fun ⟨a, ha, h⟩ => ha ▸ mk_mem_invariantsModulo_iff.2 h⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨a, rfl, mk_mem_invariantsModulo_iff.1 hx⟩

/-- **The invariant classes are the equivariant endomorphisms** of `A / I`, for every group, `q`
and genus. -/
theorem exists_endomorphism_momentIdeal_iff (a : moduliAlgebra D g) :
    (∃ f : (moduliAlgebra D g ⧸ momentIdeal D g) →ₗ[moduliAlgebra D g]
        moduliAlgebra D g ⧸ momentIdeal D g,
        f (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a ∧
        ∀ h x y, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk y →
          f (Submodule.Quotient.mk ((moduliAlgebra.action D g).act h x)) =
            Submodule.Quotient.mk ((moduliAlgebra.action D g).act h y)) ↔
      Submodule.Quotient.mk a ∈ invariantsModulo D g := by
  rw [exists_equivariant_endomorphism_iff _ fun h _ hi => act_mem_momentIdeal h hi,
    mk_mem_invariantsModulo_iff]
  exact and_iff_left_of_imp fun ha i hi => mul_mem_momentIdeal ha hi

/-- The product of two classes is the class of the product of any representatives. -/
theorem ring_mul (x y : quantumCharacterVariety D g) (a b : moduliAlgebra D g)
    (ha : x.1 = Submodule.Quotient.mk a) (hb : y.1 = Submodule.Quotient.mk b) :
    ((quantumCharacterVariety.ring D g).mul x y).1 = Submodule.Quotient.mk (a * b) := by
  change quantumCharacterVariety.mulRight y x.1 = _
  rw [ha]
  change a • y.1 = _
  rw [hb]
  rfl

/-- A scalar is the class of that scalar. -/
theorem algebra_algebraMap (c : ℂ) :
    ((quantumCharacterVariety.algebra D g).algebraMap c).1 =
      Submodule.Quotient.mk (algebraMap ℂ (moduliAlgebra D g) c) := by
  rw [Algebra.algebraMap_eq_smul_one (A := moduliAlgebra D g)]
  rfl

/-- The elements whose values have invariant classes form a subalgebra. -/
def invariantPreimage {R : Type*} [Semiring R] [Algebra ℂ R] (f : R →ₐ[ℂ] moduliAlgebra D g) :
    Subalgebra ℂ R where
  carrier := {r | Submodule.Quotient.mk (f r) ∈ invariantsModulo D g}
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, f.commutes, ← algebra_algebraMap D g c]
    exact (algebraMap ℂ (quantumCharacterVariety D g) c).2
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (⟨_, ha⟩ + ⟨_, hb⟩ : quantumCharacterVariety D g).2
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_mul, ← ring_mul D g ⟨_, ha⟩ ⟨_, hb⟩ _ _ rfl rfl]
    exact (⟨_, ha⟩ * ⟨_, hb⟩ : quantumCharacterVariety D g).2

/-- An algebra map into the moduli algebra with invariant values gives one to the classes. -/
def classHom {R : Type*} [Semiring R] [Algebra ℂ R] (f : R →ₐ[ℂ] moduliAlgebra D g)
    (hf : ∀ r, Submodule.Quotient.mk (f r) ∈ invariantsModulo D g) :
    R →ₐ[ℂ] quantumCharacterVariety D g where
  toFun r := ⟨Submodule.Quotient.mk (f r), hf r⟩
  map_one' := Subtype.ext (congrArg Submodule.Quotient.mk (map_one f))
  map_mul' r s := Subtype.ext
    ((congrArg Submodule.Quotient.mk (map_mul f r s)).trans (ring_mul D g _ _ _ _ rfl rfl).symm)
  map_zero' := Subtype.ext (congrArg Submodule.Quotient.mk (map_zero f))
  map_add' r s := Subtype.ext (congrArg Submodule.Quotient.mk (map_add f r s))
  commutes' c := Subtype.ext
    ((congrArg Submodule.Quotient.mk (f.commutes c)).trans (algebra_algebraMap D g c).symm)

@[simp]
theorem classHom_apply {R : Type*} [Semiring R] [Algebra ℂ R] (f : R →ₐ[ℂ] moduliAlgebra D g)
    (hf : ∀ r, Submodule.Quotient.mk (f r) ∈ invariantsModulo D g) (r : R) :
    (classHom D g f hf r).1 = Submodule.Quotient.mk (f r) :=
  rfl

/-- The moment ideal of the disc is zero. -/
theorem momentIdeal_zero : momentIdeal D 0 = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro _ ⟨V, ξ, rfl⟩
  simp [momentMatrix]

/-- On the disc every class is invariant. -/
theorem invariantsModulo_zero : invariantsModulo D 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, rfl⟩ := ModuliAlgebraTests.algebraMap_surjective_zero D a
  exact mk_mem_invariantsModulo_iff.2 fun h => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, (moduliAlgebra.action D 0).act_one, smul_comm,
      sub_self]
    exact zero_mem _

/-- The quantised character variety of the sphere is `ℂ`. -/
theorem algebraMap_bijective_zero :
    Function.Bijective (algebraMap ℂ (quantumCharacterVariety D 0)) := by
  let h0 : ∀ ⦃s t⦄, PresentedRel (ModuliGenerators.action G q 0)
      {r | ModuliGenerators.Relator D 0 r} s t →
      TensorAlgebra.algebraMapInv s = TensorAlgebra.algebraMapInv t := by
    rintro s _ ⟨rfl, r, hr, -⟩
    cases hr with
    | unit l hl => obtain ⟨i, -⟩ := hl; exact i.elim0
    | naturality l hl => obtain ⟨i, -⟩ := hl; exact i.elim0
    | fusion l hl => obtain ⟨i, -⟩ := hl; exact i.elim0
    | mulInv l => exact l.handle.elim0
    | handle i => exact i.elim0
    | handles l _ hl => obtain ⟨i, -⟩ := hl; exact i.elim0
  let ψ : moduliAlgebra D 0 →ₐ[ℂ] ℂ :=
    RingQuot.liftAlgHom ℂ ⟨TensorAlgebra.algebraMapInv, h0⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun x => ?_⟩
  · have hc' : algebraMap ℂ (moduliAlgebra D 0) c ∈ momentIdeal D 0 :=
      (Submodule.Quotient.mk_eq_zero _).1
        ((algebra_algebraMap D 0 c).symm.trans (congrArg Subtype.val hc))
    rw [momentIdeal_zero, Ideal.mem_bot] at hc'
    simpa using congrArg ψ hc'
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ x.1
  obtain ⟨c, rfl⟩ := ModuliAlgebraTests.algebraMap_surjective_zero D a
  exact ⟨c, Subtype.ext ((algebra_algebraMap D 0 c).trans ha)⟩

section MomentIdeal

variable {D g} in
/-- **On objects of `Rep(G)` the generators of the moment ideal are central**, at the roots of unity
of the quantum Frobenius. -/
theorem entriesOf_momentMatrix_sub_one_mem_center (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1) (V : FreeLusztigRep G ℂ q) (hV : V.obj.smallInvariants = ⊤)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (momentMatrix D g V - 1) ξ ∈ Subalgebra.center ℂ (moduliAlgebra D g) := by
  have : FiniteDimensional ℂ V.obj.V := V.property.1
  refine entrySpan_le_of_coef (X := momentMatrix D g V - 1)
    (S := (Subalgebra.center ℂ (moduliAlgebra D g)).toSubmodule) (fun v φ => ?_) ⟨ξ, rfl⟩
  rw [coef, map_sub, LinearMap.sub_apply]
  exact sub_mem (ModuliAlgebraTests.coef_momentMatrix_mem_center V hq hD hV v φ)
    ((congrArg (· ∈ Subalgebra.center ℂ (moduliAlgebra D g)) (coef_one v φ)).mpr
      (Subalgebra.algebraMap_mem _ _))

/-- **The quantum traces of the loops are elements of the quantised character variety**, for every
group, unit `q` and genus. -/
theorem mk_trace_mem_invariantsModulo (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    Submodule.Quotient.mk (entriesOf (loopMatrix D g l V) (LinearMap.trace ℂ V.obj.V ∘ₗ
        LinearMap.mulLeft ℂ (V.obj.ρ (.K G.latticeDatum ℂ q (-G.twoRhoCoweight))))) ∈
      invariantsModulo D g := by
  refine mk_mem_invariantsModulo_iff.2 fun h => ?_
  have hw := RestrictedUq.isPivotalElem_K (R := G.latticeDatum) ℂ q G.twoRhoCoweight
    G.twoRhoCoweight_root
  have key : coadjointAction V.obj.ρ h (LinearMap.trace ℂ V.obj.V ∘ₗ
      LinearMap.mulLeft ℂ (V.obj.ρ (.K G.latticeDatum ℂ q (-G.twoRhoCoweight)))) =
        Coalgebra.counit (R := ℂ) h • (LinearMap.trace ℂ V.obj.V ∘ₗ
          LinearMap.mulLeft ℂ (V.obj.ρ (.K G.latticeDatum ℂ q (-G.twoRhoCoweight)))) := by
    rw [← RestrictedUq.antipode_K]
    exact FurtherNotions.ModuliAlgebra.trace_mulLeft_comp_conjMap hw h
  rw [act_entriesOf_loopMatrix, key, map_smul, sub_self]
  exact zero_mem _

/-- **The boundary is trivial in the quantised character variety**: the class of an entry of the
boundary matrix is the scalar that is this entry of the unit matrix. -/
theorem mk_entriesOf_momentMatrix (V : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    (Submodule.Quotient.mk (entriesOf (momentMatrix D g V) ξ) :
      moduliAlgebra D g ⧸ momentIdeal D g) =
        (algebraMap ℂ (quantumCharacterVariety D g) (ξ 1)).1 := by
  refine Eq.trans ?_ (algebra_algebraMap D g (ξ 1)).symm
  refine (Submodule.Quotient.eq _).2 (Ideal.subset_span ⟨V, ξ, ?_⟩)
  rw [map_sub, LinearMap.sub_apply, Algebra.TensorProduct.one_def, entriesOf_tmul,
    Algebra.algebraMap_eq_smul_one]

/-- A map of algebras that kills the moment ideal descends to the quantised character variety. -/
theorem exists_algHom_of_momentIdeal_le_ker {B : Type*} [Ring B] [Algebra ℂ B]
    (φ : moduliAlgebra D g →ₐ[ℂ] B) (h : momentIdeal D g ≤ RingHom.ker φ) :
    ∃ ψ : quantumCharacterVariety D g →ₐ[ℂ] B, ∀ (x : quantumCharacterVariety D g) (a),
      x.1 = Submodule.Quotient.mk a → ψ x = φ a := by
  let f : (moduliAlgebra D g ⧸ momentIdeal D g) →+ B :=
    QuotientAddGroup.lift _ φ.toRingHom.toAddMonoidHom fun a ha => h ha
  have hf : ∀ (x : quantumCharacterVariety D g) (a), x.1 = Submodule.Quotient.mk a → f x.1 = φ a :=
    fun x a hx => hx ▸ rfl
  refine ⟨{ toFun := fun x => f x.1, map_one' := ?_, map_mul' := ?_, map_zero' := map_zero f,
            map_add' := fun x y => map_add f x.1 y.1, commutes' := ?_ }, hf⟩
  · exact (hf 1 1 rfl).trans (map_one φ)
  · intro x y
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ x.1
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ y.1
    exact (hf (x * y) (a * b) (ring_mul D g x y a b ha.symm hb.symm)).trans
      ((map_mul φ a b).trans (congrArg₂ _ (hf x a ha.symm).symm (hf y b hb.symm).symm))
  · intro c
    exact (hf _ _ (algebra_algebraMap D g c)).trans (φ.commutes c)

end MomentIdeal

section MomentMap

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (g : ℕ)

open MonoidalCategory FurtherNotions.ModuliAlgebra in
/-- **The moment ideal is `A μ_q (ker ε)`**, for every group, unit `q` and genus: here `m` is the
quantum moment map of the coend algebra `O_q(G)` that has the coefficients of the boundary matrices
as values, and `ε` is the counit, given by the evaluations. -/
theorem exists_momentMap_momentIdeal_eq :
    letI := braided D
    ∀ F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q),
      ∃ (m : F.X ⟶ moduliObject D g) (ε : F.X ⟶ 𝟙_ _), F.IsQuantumMomentMap m ∧
        (∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
          (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
          lin (F.ι V ≫ m) (f ⊗ₜ[ℂ] v) =
            toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f))) ∧
        (∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V], F.ι V ≫ ε = ε_ V (Vᘁ)) ∧
        momentIdeal D g = Ideal.span {a | ∃ x, lin ε x = (0 : ℂ) ∧ toRep D g a = lin m x} := by
  let _ := braided D
  intro F
  obtain ⟨m, hm, hv⟩ := exists_isQuantumMomentMap g (isRBraiding_braided D) F
  obtain ⟨ε, hε⟩ := exists_counit F
  exact ⟨m, ε, hm, hv, hε, momentIdeal_eq_span hm hv hε⟩

open MonoidalCategory FurtherNotions.ModuliAlgebra FurtherNotions.MomentReduction in
/-- **The quantised character variety is the quantum Hamiltonian reduction** of the moduli algebra
at the counit in the sense of algebras in `Rep_q(G)`, the invariants of the relative tensor product
over `O_q(G)`, along the moment map `φ` that has the coefficients of the boundary matrices as
values. -/
theorem exists_isHamiltonianReduction :
    letI := braided D
    ∀ (F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))
      (ε : F.toMon ⟶ Mon.trivial (LocallyFiniteLusztigRep G ℂ q)), F.IsCounit ε →
      ∃ φ : F.toMon ⟶ Mon.mk (moduliObject D g),
        (∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
          (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
          lin (F.ι V ≫ φ.hom) (f ⊗ₜ[ℂ] v) =
            toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f))) ∧
        Bimod.IsHamiltonianReduction ℂ (quantumCharacterVariety D g) φ ε := by
  let _ := braided D
  intro F ε hε
  obtain ⟨m, hm, hv⟩ := exists_isQuantumMomentMap g (isRBraiding_braided D) F
  exact ⟨Mon.Hom.mk' (M := F.toMon) m hm.1 hm.2.1, hv, isHamiltonianReduction hm hv hε⟩

end MomentMap

section Torus

open TorusModel ModuliAlgebraTests
open QuantumGroup.FrobeniusExample (datum zeta orderOf_zeta)
open scoped RingTheory.LinearMap
open Coalgebra

variable {g : ℕ}

variable [IsEmpty I]

/-- For a torus the ideal of the moment map acts as `0` on the functions on `Λ ^ g`. -/
theorem momentIdeal_le_ker :
    momentIdeal D g ≤ RingHom.ker (torusModel (g := g) D).toRingHom := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨V, ξ, rfl⟩
  change torusModel D (entriesOf (momentMatrix D g V - 1) ξ) = 0
  rw [← entriesOf_map, map_sub, map_one, map_torusModel_momentMatrix, sub_self, map_zero,
    LinearMap.zero_apply]

/-- For a torus the character variety is not zero. -/
theorem nontrivial_torus : Nontrivial (quantumCharacterVariety D g) := by
  refine ⟨1, 0, fun h => ?_⟩
  have h1 : (1 : moduliAlgebra D g) ∈ momentIdeal D g :=
    (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h)
  have h2 : torusModel D (1 : moduliAlgebra D g) = 0 := momentIdeal_le_ker D h1
  rw [map_one] at h2
  exact one_ne_zero h2

/-- For `GL₁` at a cube root of unity the character varieties are not zero. -/
theorem nontrivial_glOne : ∀ g : ℕ, Nontrivial (quantumCharacterVariety datum g) :=
  fun _ => nontrivial_torus datum

/-- For a torus the ideal of the moment map is `0`. -/
theorem momentIdeal_eq_bot_torus : momentIdeal D g = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro _ ⟨V, ξ, rfl⟩
  rw [TorusMomentMap.momentMatrix_eq_one, sub_self, map_zero, LinearMap.zero_apply]

/-- The endomorphisms of the line are scalars, so that their conjugation is the counit. -/
theorem coadjointAction_basicEntry (h : RestrictedUq (ReductiveDatum.torus ℤ).latticeDatum ℂ zeta) :
    coadjointAction basicLine.obj.ρ h basicEntry = Coalgebra.counit (R := ℂ) h • basicEntry := by
  refine LinearMap.ext fun M => ?_
  have hM : M = basicEntry M • (1 : Module.End ℂ basicLine.obj.V) :=
    LinearMap.ext_ring (mul_one (basicEntry M)).symm
  rw [coadjointAction_apply, hM, map_smul]
  have h1 : conjMap basicLine.obj.ρ h 1 = Coalgebra.counit (R := ℂ) h • 1 := by
    rw [conjMap_apply basicLine.obj.ρ _ _ _ (ℛ ℂ h).eq]
    simp only [mul_one, ← map_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit,
      Algebra.algebraMap_eq_smul_one]
    rw [map_smul, map_one]
  rw [h1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- A generator that is invariant up to the counit gives an invariant class. -/
theorem act_mk_ι_eq {k H X : Type*} [CommRing k] [Ring H] [Bialgebra k H] [AddCommGroup X]
    [Module k X] (ρ : H →ₐ[k] Module.End k X) (S : Set (TensorAlgebra k X)) (x : X) (h : H)
    (hx : ρ h x = Coalgebra.counit (R := k) h • x) :
    (PresentedAlgebra.action ρ S).act h (PresentedAlgebra.mk ρ S (TensorAlgebra.ι k x)) =
      Coalgebra.counit (R := k) h • PresentedAlgebra.mk ρ S (TensorAlgebra.ι k x) := by
  rw [PresentedAlgebra.action_mk, tensorAct_ι, hx, map_smul, map_smul]

open Classical in
/-- An invariant functional gives an invariant generator. -/
theorem exists_ι_eq_entry {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {κ : Type*}
    {V : κ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] [∀ j, Module.Finite k (V j)]
    [∀ j, Module.Free k (V j)] (ρ : ∀ j, H →ₐ[k] Module.End k (V j)) (j : κ)
    (ξ : Module.Dual k (Module.End k (V j)))
    (hξ : ∀ h, coadjointAction (ρ j) h ξ = Coalgebra.counit (R := k) h • ξ) :
    ∃ x : EntrySpace k V, entriesOf (universalMatrix k V j) ξ = TensorAlgebra.ι k x ∧
      ∀ h, entryAction ρ h x = Coalgebra.counit (R := k) h • x := by
  refine ⟨DFinsupp.single j ξ, ?_, fun h => ?_⟩
  · rw [universalMatrix, entriesOf_ofEntries]
    rfl
  · rw [entryAction_single, hξ, DFinsupp.single_smul]

/-- The entry of a loop on the line is an invariant class. -/
theorem entriesOf_loopMatrix_mem (l : SurfaceLoop 1) :
    Submodule.Quotient.mk (entriesOf (loopMatrix datum 1 l basicLine) basicEntry) ∈
      invariantsModulo datum 1 := by
  obtain ⟨x, hx0, hinv⟩ := exists_ι_eq_entry
    (fun j : SurfaceLoop 1 × FreeLusztigRep (ReductiveDatum.torus ℤ) ℂ zeta => j.2.obj.ρ)
    (l, basicLine) basicEntry coadjointAction_basicEntry
  have hx : entriesOf (loopMatrix datum 1 l basicLine) basicEntry =
      moduliAlgebra.mk datum 1 (TensorAlgebra.ι ℂ x) :=
    (entriesOf_map _ _ _).trans (congrArg _ hx0)
  have key : ∀ h, (moduliAlgebra.action datum 1).act h
      (entriesOf (loopMatrix datum 1 l basicLine) basicEntry) =
        Coalgebra.counit (R := ℂ) h • entriesOf (loopMatrix datum 1 l basicLine) basicEntry :=
    fun h => (congrArg _ hx).trans
      ((act_mk_ι_eq _ _ x h (hinv h)).trans (congrArg _ hx.symm))
  exact mk_mem_invariantsModulo_iff.2 fun h => (sub_eq_zero.2 (key h)).symm ▸ zero_mem _

/-- For `GL₁` at a cube root of unity the character variety of the surface of genus `1` is not
commutative. -/
theorem exists_not_commute_glOne :
    ∃ a b : quantumCharacterVariety datum 1, a * b ≠ b * a := by
  let x := entriesOf (loopMatrix datum 1 (.a 0) basicLine) basicEntry
  let y := entriesOf (loopMatrix datum 1 (.b 0) basicLine) basicEntry
  let X : quantumCharacterVariety datum 1 := ⟨_, entriesOf_loopMatrix_mem (.a 0)⟩
  let Y : quantumCharacterVariety datum 1 := ⟨_, entriesOf_loopMatrix_mem (.b 0)⟩
  refine ⟨X, Y, fun h => ?_⟩
  have h' : (Submodule.Quotient.mk (x * y) : moduliAlgebra datum 1 ⧸ momentIdeal datum 1) =
      Submodule.Quotient.mk (y * x) :=
    ((ring_mul datum 1 X Y x y rfl rfl).symm.trans (congrArg Subtype.val h)).trans
      (ring_mul datum 1 Y X y x rfl rfl)
  have h0 : torusModel datum (x * y - y * x) = 0 :=
    momentIdeal_le_ker datum ((Submodule.Quotient.eq _).1 h')
  rw [map_sub, sub_eq_zero] at h0
  simp only [x, y, map_mul, ← entriesOf_map, map_torusModel_loopMatrix, loopMat,
    entriesOf_diag_basicLine, loopOp, opA_mul_opB] at h0
  have h3 := congrFun (LinearMap.congr_fun h0 fun _ => (1 : ℂ)) fun _ => (0 : ℤ)
  have h4 : ((((zeta * zeta)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    simpa [opA, opB, RibbonDatum.bicharacter, datum] using h3
  have h5 : zeta ^ 2 = 1 := by
    rw [pow_two]
    exact inv_eq_one.1 (Units.val_eq_one.1 h4)
  have h6 := orderOf_dvd_of_pow_eq_one h5
  rw [orderOf_zeta] at h6
  norm_num at h6

end Torus

section SLTwo

/-- **For `SL₂` at `q = 1` and one handle the moment ideal is not zero.** -/
theorem momentIdeal_ne_bot_slTwo : momentIdeal slTwoClassical 1 ≠ ⊥ := fun h => by
  obtain ⟨V, ξ, hne⟩ := exists_entriesOf_momentMatrix_sub_one_ne_zero
  have hmem : entriesOf (momentMatrix slTwoClassical 1 V - 1) ξ ∈ momentIdeal slTwoClassical 1 :=
    Ideal.subset_span ⟨V, ξ, rfl⟩
  rw [h, Ideal.mem_bot] at hmem
  exact hne hmem

/-- **For `SL₂` at `q = 1` the moment ideal is proper**, in every genus. -/
theorem momentIdeal_ne_top_slTwo (g : ℕ) : momentIdeal slTwoClassical g ≠ ⊤ := fun h => by
  obtain ⟨φ, hφ⟩ := exists_point_momentMatrix_eq_one g
  have hle : momentIdeal slTwoClassical g ≤ RingHom.ker φ.toRingHom := Ideal.span_le.2 <| by
    rintro _ ⟨V, ξ, rfl⟩
    change φ (entriesOf (momentMatrix slTwoClassical g V - 1) ξ) = 0
    rw [← entriesOf_map, map_sub, map_one, hφ, sub_self, map_zero, LinearMap.zero_apply]
  have h1 : φ 1 = 0 := hle (h ▸ Submodule.mem_top)
  rw [map_one] at h1
  exact one_ne_zero h1

/-- For `SL₂` at `q = 1` the character variety is not zero, in every genus. -/
theorem nontrivial_slTwo (g : ℕ) : Nontrivial (quantumCharacterVariety slTwoClassical g) :=
  ⟨1, 0, fun h => momentIdeal_ne_top_slTwo g
    ((Ideal.eq_top_iff_one _).2 ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h)))⟩

open scoped MatrixGroups
open FurtherTheory

variable {g : ℕ}

/-- **The points of the moment ideal of `SL₂` at `q = 1`**: a tuple `A i`, `B i` of matrices is a
point of the moduli algebra, and this point kills the moment ideal exactly when the product of the
commutators of `B i` and `(A i)⁻¹` is `1`. -/
theorem exists_slTwoPoint_momentIdeal_iff (A B : Fin g → SL(2, ℂ)) :
    ∃ φ : moduliAlgebra slTwoClassical g →ₐ[ℂ] ℂ,
      (∀ i, (show Module.End ℂ (Fin 2 → ℂ) from
        matrixValue φ (loopMatrix slTwoClassical g (.a i) slTwoVector)) = Matrix.toLin' (A i).1) ∧
      (∀ i, (show Module.End ℂ (Fin 2 → ℂ) from
        matrixValue φ (loopMatrix slTwoClassical g (.b i) slTwoVector)) = Matrix.toLin' (B i).1) ∧
      (momentIdeal slTwoClassical g ≤ RingHom.ker φ ↔
        (List.ofFn fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod = 1) :=
  FurtherNotions.exists_slTwoPoint_momentIdeal_iff A B

/-- **For `SL₂` at every root of unity the quantised character variety is not zero**, in every
genus. -/
theorem nontrivial_sl2 (s : ℂˣ) (hs : IsOfFinOrder (s ^ 2)) (g : ℕ) :
    Nontrivial (quantumCharacterVariety (LusztigRep.sl2RibbonDatum ℂ s) g) :=
  ShortProofs.CharacterVariety.Vacuum.nontrivial_quantumCharacterVariety_sl2 hs g

/-- **The moment ideal is not two-sided**: for `SL₂` at a root of unity with `q² ≠ 1` and in
positive genus, the product of an element of the ideal with another element need not lie in the
ideal. -/
theorem momentIdeal_not_isTwoSided (s : ℂˣ) (hs : IsOfFinOrder (s ^ 2)) (h4 : s ^ 4 ≠ 1)
    (i : Fin g) : ∃ a ∈ momentIdeal (LusztigRep.sl2RibbonDatum ℂ s) g,
      ∃ b, a * b ∉ momentIdeal (LusztigRep.sl2RibbonDatum ℂ s) g := by
  by_contra! h
  have : (momentIdeal (LusztigRep.sl2RibbonDatum ℂ s) g).IsTwoSided := ⟨fun b ha => h _ ha b⟩
  let π : moduliAlgebra (LusztigRep.sl2RibbonDatum ℂ s) g →ₐ[ℂ]
      moduliAlgebra (LusztigRep.sl2RibbonDatum ℂ s) g ⧸
        momentIdeal (LusztigRep.sl2RibbonDatum ℂ s) g := Ideal.Quotient.mkₐ ℂ _
  have h1 := SLTwoMoment.one_eq_zero_of_mapMatrix_momentMatrix (φ := π) h4 i
    ((FurtherNotions.momentIdeal_le_ker_iff π).1 (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha) _)
  have := nontrivial_sl2 s hs g
  refine one_ne_zero (α := quantumCharacterVariety (LusztigRep.sl2RibbonDatum ℂ s) g)
    (Subtype.ext ?_)
  exact h1

/-- **The classical limit is commutative**: for `SL₂` at `q = 1` the quantised character variety is a
commutative algebra. -/
theorem mul_comm_slTwo (x y : quantumCharacterVariety slTwoClassical g) : x * y = y * x := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ x.1
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ y.1
  refine Subtype.ext ((ring_mul _ g x y a b ha.symm hb.symm).trans (Eq.trans ?_
    (ring_mul _ g y x b a hb.symm ha.symm).symm))
  rw [mul_comm_of_rMatrix_eq_one rMatrix_slTwo_one]

/-- The class of the trace of a loop on the vector representation of `SL₂`. -/
def traceClass (l : SurfaceLoop g) : quantumCharacterVariety slTwoClassical g :=
  ⟨_, mk_trace_mem_invariantsModulo slTwoClassical g l slTwoVector⟩

/-- **A representation of the fundamental group is a point of the quantised character variety** of
`SL₂` at `q = 1`, where the trace of a loop has its value. -/
theorem exists_algHom_slTwo (A B : Fin g → SL(2, ℂ))
    (h : (List.ofFn fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod = 1) :
    ∃ χ : quantumCharacterVariety slTwoClassical g →ₐ[ℂ] ℂ, ∀ i,
      χ (traceClass (.a i)) = (A i).1.trace ∧ χ (traceClass (.b i)) = (B i).1.trace := by
  obtain ⟨φ, hA, hB, hφ⟩ := exists_slTwoPoint_momentIdeal_iff A B
  obtain ⟨χ, hχ⟩ := exists_algHom_of_momentIdeal_le_ker slTwoClassical g φ (hφ.2 h)
  have key : ∀ (l : SurfaceLoop g) (M : Matrix (Fin 2) (Fin 2) ℂ), (show Module.End ℂ (Fin 2 → ℂ) from
      matrixValue φ (loopMatrix slTwoClassical g l slTwoVector)) = Matrix.toLin' M →
      χ (traceClass l) = M.trace := fun l M hM => by
    refine (hχ _ _ rfl).trans ((apply_entriesOf φ _ _).trans ?_)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, rho_K_eq_one, one_mul]
    refine (congrArg (LinearMap.trace ℂ (Fin 2 → ℂ)) hM).trans ?_
    exact Matrix.trace_toLin'_eq M
  exact ⟨χ, fun i => ⟨key _ _ (hA i), key _ _ (hB i)⟩⟩

/-- The trace of a loop `b i` is no scalar, so that for `SL₂` at `q = 1` and positive genus the
quantised character variety is larger than `ℂ`. -/
theorem traceClass_ne_algebraMap (i : Fin g) (c : ℂ) :
    traceClass (.b i) ≠ algebraMap ℂ (quantumCharacterVariety slTwoClassical g) c := fun h => by
  let w : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  obtain ⟨χ, hχ⟩ := exists_algHom_slTwo (g := g) (fun _ => 1) (fun _ => 1) (by simp)
  obtain ⟨χ', hχ'⟩ := exists_algHom_slTwo (g := g) (fun _ => 1) (fun _ => w) (by simp)
  have h1 := (hχ i).2
  have h2 := (hχ' i).2
  rw [h, AlgHom.commutes] at h1 h2
  have h3 := h1.symm.trans h2
  simp [w, Matrix.trace_fin_two] at h3

open ModuliAlgebraTests in
/-- **Not every class is an element**: for `SL₂` at `q = 1` the class of the first entry of the matrix
of a loop `b i` is not invariant. -/
theorem mk_entry_notMem_invariantsModulo (i : Fin g) :
    Submodule.Quotient.mk (slTwoMatrix slTwoClassical (.b i) 0 0) ∉
      invariantsModulo slTwoClassical g := by
  intro h
  let u : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  obtain ⟨φ, -, hB, hφ⟩ := exists_slTwoPoint_momentIdeal_iff (g := g) (fun _ => 1) (fun _ => u)
  have h1 := mk_mem_invariantsModulo_iff.1 h
    (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) 0 1)
  have h2 := congrFun₂ (action_slTwoMatrix slTwoClassical (l := .b i) ⟨i, Or.inr rfl⟩ rfl).2.1 0 0
  rw [Matrix.map_apply] at h2
  rw [h2] at h1
  have h3 : φ (slTwoMatrix slTwoClassical (.b i) 1 0) = 1 := by
    refine (apply_entriesOf φ _ _).trans ((congrArg _ (hB i)).trans ?_)
    simp [u]
  have h4 := hφ.2 (by simp) h1
  rw [RestrictedUq.counit_E, if_neg one_ne_zero, zero_smul, sub_zero] at h4
  have h5 : φ (-(((1 : ℂˣ) ^ 2 : ℂˣ) : ℂ) ^ 2 • slTwoMatrix slTwoClassical (.b i) 1 0) = 0 := h4
  rw [map_smul, h3] at h5
  simp at h5

end SLTwo

end ChainFactorization.HamiltonianReductionTests

end
