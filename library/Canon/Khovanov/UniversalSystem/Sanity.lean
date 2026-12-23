/-
Tests for the universal graded rank two Frobenius system.
-/
import Canon.Khovanov.UniversalSystem
import Canon.Khovanov.RankTwoFrobenius.Sanity
import Canon.Lemmas.SharedLemmasB.CircleAlgebraGrading
import Canon.Lemmas.Checks.Khovanov.UniversalGradings

/-!
# Tests for the universal graded rank two system

The degrees of the monomials and of `X`, the relation, trace and comultiplication, the universal
property, the uniqueness of the parts of an element, the degrees that the ground ring inherits, the
degree of a graded system, the degrees of the values of surfaces and the algebra of a circle with
its quantum degrees.
-/

namespace KhovanovB

open scoped TensorProduct QuadraticAlgebra

namespace UniversalSystemSanity

universe u

variable {R : Type u} [CommRing R] {d : ℤ}

/-- Property. In a graded system a nonzero element has at most one degree. -/
theorem eq_zero_of_mem_of_mem (S : GradedFrobeniusSystem.{u, u} R d) {i j : ℤ} (hij : i ≠ j)
    {a : S.toSystem.carrier} (hi : a ∈ S.grading i) (hj : a ∈ S.grading j) : a = 0 :=
  AddSubgroup.disjoint_def.1 (DirectSum.IsInternal.addSubgroup_iSupIndep S.isInternal i) hi
    (AddSubgroup.mem_iSup_of_mem j (AddSubgroup.mem_iSup_of_mem hij.symm hj))

/-- Property. The ground ring has the degrees that it inherits from the algebra containing it. -/
theorem mem_ringGrading_iff (S : GradedFrobeniusSystem.{u, u} R d) {i : ℤ} {r : R} :
    r ∈ S.ringGrading i ↔ algebraMap R S.toSystem.carrier r ∈ S.grading i := by
  have hmap : ∀ j, ∀ s ∈ S.ringGrading j, algebraMap R S.toSystem.carrier s ∈ S.grading j :=
    fun j s hs => by simpa [Algebra.smul_def] using S.smul_mem hs S.graded.one_mem
  refine ⟨hmap i r, fun h => ?_⟩
  obtain ⟨f, rfl⟩ := S.ringIsInternal.surjective r
  let g : ∀ j, S.ringGrading j →+ S.grading j := fun j =>
    ((algebraMap R S.toSystem.carrier : R →+ S.toSystem.carrier).comp
      (S.ringGrading j).subtype).codRestrict (S.grading j) fun s => hmap j s s.2
  have hg : (DirectSum.coeAddMonoidHom S.grading).comp (DirectSum.map g) =
      (algebraMap R S.toSystem.carrier : R →+ S.toSystem.carrier).comp
        (DirectSum.coeAddMonoidHom S.ringGrading) :=
    DirectSum.addHom_ext fun j s => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DirectSum.map_of,
        DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
  have he : DirectSum.map g f = DirectSum.of (fun j => S.grading j) i ⟨_, h⟩ :=
    S.isInternal.injective ((DFunLike.congr_fun hg f).trans
      (DirectSum.coeAddMonoidHom_of S.grading i ⟨_, h⟩).symm)
  have hf : f = DirectSum.of (fun j => S.ringGrading j) i (f i) := by
    refine DirectSum.ext fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [DirectSum.of_eq_same]
    · have h0 := DFunLike.congr_fun he j
      rw [DirectSum.map_apply, DirectSum.of_eq_of_ne _ _ _ hj] at h0
      rw [DirectSum.of_eq_of_ne _ _ _ hj]
      exact Subtype.ext (S.algebraMap_injective ((congrArg Subtype.val h0).trans (map_zero _).symm))
  rw [hf, DirectSum.coeAddMonoidHom_of]
  exact (f i).2

/-- Non-example. The zero algebra, a commutative Frobenius algebra over every ring, belongs to no
graded system over a nonzero ring. -/
theorem nontrivial_carrier [Nontrivial R] (S : GradedFrobeniusSystem.{u, u} R d) :
    Nontrivial S.toSystem.carrier :=
  S.algebraMap_injective.nontrivial

/-- Property. An element of trace `1` that is homogeneous has the degree of the system. -/
theorem degree_eq [Nontrivial R] (S : GradedFrobeniusSystem.{u, u} R d) {n : ℤ}
    {a : S.toSystem.carrier} (ha : a ∈ S.grading n) (h1 : Coalgebra.counit (R := R) a = 1) :
    n = d := by
  by_contra hne
  refine one_ne_zero (α := R) ?_
  exact AddSubgroup.disjoint_def.1
    (DirectSum.IsInternal.addSubgroup_iSupIndep S.ringIsInternal (n - d))
    (h1 ▸ S.counit_mem n a ha) (AddSubgroup.mem_iSup_of_mem 0
      (AddSubgroup.mem_iSup_of_mem (sub_ne_zero.2 hne).symm S.ringGraded.one_mem))

/-- Non-example. A specialisation such as `X² = 1` collapses the grading: no nontrivial graded
system has an element of nonzero degree that squares to `1`. -/
theorem one_eq_zero_of_sq_eq_one (S : GradedFrobeniusSystem.{u, u} R d) {n : ℤ} (hn : n ≠ 0)
    {x : S.toSystem.carrier} (hx : x ∈ S.grading n) (h : x * x = 1) :
    (1 : S.toSystem.carrier) = 0 :=
  eq_zero_of_mem_of_mem S (i := n + n) (j := 0) (by omega) (h ▸ S.graded.mul_mem hx hx)
    S.graded.one_mem

/-- Example. Over itself a graded ring is a graded system of degree `0`. -/
theorem exists_self (𝒜 : ℤ → AddSubgroup R) (h : SetLike.GradedMonoid 𝒜)
    (hi : DirectSum.IsInternal 𝒜) :
    ∃ S : GradedFrobeniusSystem.{u, u} R 0, S.ringGrading = 𝒜 ∧
      Function.Bijective (algebraMap R S.toSystem.carrier) := by
  let := FrobeniusAlgebra.self R
  refine ⟨{ toSystem := .of R R
            algebraMap_injective := fun _ _ e => e
            ringGrading := 𝒜
            grading := 𝒜
            ringGraded := h
            ringIsInternal := hi
            graded := h
            isInternal := hi
            smul_mem := fun _ _ _ _ hr ha => h.mul_mem hr ha
            counit_mem := fun n a ha => by simpa using ha
            comul_mem := fun n a ha => AddSubgroup.subset_closure
              ⟨0, n, by simp, 1, h.one_mem, a, ha, by simp⟩ }, rfl, Function.bijective_id⟩

/-- Property. A handle raises the degree by `d`: the product of the comultiplication of `1` has
degree `d`, and so the value of the sphere has degree `-d` and that of the torus degree `0`. -/
theorem handle_mem (S : GradedFrobeniusSystem.{u, u} R d) :
    LinearMap.mul' R S.toSystem.carrier (Coalgebra.comul (R := R) 1) ∈ S.grading d ∧
      Coalgebra.counit (R := R) (1 : S.toSystem.carrier) ∈ S.ringGrading (-d) ∧
      Coalgebra.counit (R := R)
        (LinearMap.mul' R S.toSystem.carrier (Coalgebra.comul (R := R) 1)) ∈ S.ringGrading 0 := by
  have h : LinearMap.mul' R S.toSystem.carrier (Coalgebra.comul (R := R) 1) ∈ S.grading d := by
    have h1 := S.comul_mem 0 1 S.graded.one_mem
    have h2 : AddSubgroup.closure {z | ∃ i j, i + j = 0 + d ∧ ∃ x ∈ S.grading i,
        ∃ y ∈ S.grading j, z = x ⊗ₜ[R] y} ≤
          (S.grading d).comap (LinearMap.mul' R S.toSystem.carrier).toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, j, hij, x, hx, y, hy, rfl⟩
      have h3 := S.graded.mul_mem hx hy
      rw [hij, zero_add] at h3
      exact h3
    exact h2 h1
  refine ⟨h, ?_, ?_⟩
  · simpa using S.counit_mem 0 1 S.graded.one_mem
  · simpa using S.counit_mem d _ h

/-- Values. In `F₅` the variables have degrees `2` and `4` and not each other's, and an element
`X` of degree `2` and trace `1` solves `X² = hX + t`, while the trace of `1` is `0`. -/
theorem universal_values :
    universalH ∈ universalRankTwo.ringGrading 2 ∧ universalT ∈ universalRankTwo.ringGrading 4 ∧
      universalH ∉ universalRankTwo.ringGrading 4 ∧
      Coalgebra.counit (R := UniversalRing) (1 : universalRankTwo.toSystem) = 0 ∧
      ∃ x : universalRankTwo.toSystem, x ∈ universalRankTwo.grading 2 ∧
        Coalgebra.counit (R := UniversalRing) x = 1 ∧ x * x = universalH • x + universalT • 1 := by
  refine ⟨MvPolynomial.isWeightedHomogeneous_X ℤ _ _, MvPolynomial.isWeightedHomogeneous_X ℤ _ _,
    fun e => ?_, rfl, (ω : QuadraticAlgebra UniversalRing universalT universalH),
    ⟨by simp, by simpa using SetLike.one_mem_graded universalGrading⟩, rfl,
    (QuadraticAlgebra.omega_mul_omega_eq_add).trans (add_comm _ _)⟩
  exact absurd (MvPolynomial.IsWeightedHomogeneous.inj_right (MvPolynomial.X_ne_zero 0) e
    (MvPolynomial.isWeightedHomogeneous_X ℤ _ _)) (by decide)

/-- Value. The comultiplication of `F₅` on its basis: the algebra is free over `ℤ[h, t]` on `1` and
an element `x` of degree `2`, with `Δ 1 = 1 ⊗ x + x ⊗ 1 - h (1 ⊗ 1)` and
`Δ x = x ⊗ x + t (1 ⊗ 1)`. -/
theorem universal_comul :
    ∃ x : universalRankTwo.toSystem, x ∈ universalRankTwo.grading 2 ∧
      Function.Bijective (fun p : UniversalRing × UniversalRing =>
        p.1 • (1 : universalRankTwo.toSystem) + p.2 • x) ∧
      Coalgebra.comul (R := UniversalRing) (1 : universalRankTwo.toSystem) =
        1 ⊗ₜ[UniversalRing] x + x ⊗ₜ[UniversalRing] 1 - universalH • (1 ⊗ₜ[UniversalRing] 1) ∧
      Coalgebra.comul (R := UniversalRing) x =
        x ⊗ₜ[UniversalRing] x + universalT • (1 ⊗ₜ[UniversalRing] 1) := by
  refine ⟨(ω : QuadraticAlgebra UniversalRing universalT universalH),
    ⟨by simp, by simpa using SetLike.one_mem_graded universalGrading⟩,
    ⟨fun p q e => ?_, fun z => ?_⟩,
    rankTwoComul_one universalH universalT, rankTwoComul_omega universalH universalT⟩
  · change p.1 • (1 : QuadraticAlgebra UniversalRing universalT universalH) +
      p.2 • (ω : QuadraticAlgebra UniversalRing universalT universalH) =
      q.1 • (1 : QuadraticAlgebra UniversalRing universalT universalH) +
      q.2 • (ω : QuadraticAlgebra UniversalRing universalT universalH) at e
    exact Prod.ext (by simpa using congrArg QuadraticAlgebra.re e)
      (by simpa using congrArg QuadraticAlgebra.im e)
  · let w : QuadraticAlgebra UniversalRing universalT universalH := z
    exact ⟨(w.re, w.im), show w.re • (1 : QuadraticAlgebra UniversalRing universalT universalH) +
      w.im • (ω : QuadraticAlgebra UniversalRing universalT universalH) = w from
        QuadraticAlgebra.ext (by simp) (by simp)⟩

/-- Value. The monomial `h ^ a * t ^ b` has degree `2 a + 4 b` and no other. -/
theorem monomial_mem_iff (a b : ℕ) (n : ℤ) :
    universalH ^ a * universalT ^ b ∈ universalRankTwo.ringGrading n ↔ n = 2 * a + 4 * b := by
  have h : universalH ^ a * universalT ^ b ∈ universalRankTwo.ringGrading (2 * a + 4 * b) := by
    have h1 := (MvPolynomial.isWeightedHomogeneous_X ℤ ![(2 : ℤ), 4] 0).pow a
    have h2 := (MvPolynomial.isWeightedHomogeneous_X ℤ ![(2 : ℤ), 4] 1).pow b
    rw [mul_comm (2 : ℤ), mul_comm (4 : ℤ)]
    change MvPolynomial.IsWeightedHomogeneous _ _ _
    simpa using h1.mul h2
  refine ⟨fun h' => MvPolynomial.IsWeightedHomogeneous.inj_right ?_ h' h, fun e => e ▸ h⟩
  exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero 1))

/-- Value. The integers are the part of degree `0` of the ground ring. -/
theorem mem_ringGrading_zero_iff (p : UniversalRing) :
    p ∈ universalRankTwo.ringGrading 0 ↔ ∃ k : ℤ, p = MvPolynomial.C k := by
  refine ⟨fun h => ⟨p.coeff 0, ?_⟩, ?_⟩
  · ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · rw [hm]
    · by_contra hp
      have h0 := h hp
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h0
      simp at h0
      refine hm (Finsupp.ext fun i => ?_)
      fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    exact MvPolynomial.isWeightedHomogeneous_C _ k

/-- Property. The degrees of `h`, `t` and `X` leave no choice: `F₅` is the only graded system with
its algebra, trace and comultiplication in which `h` and `t` have the degrees `2` and `4` and a
solution of `X² = hX + t` with trace `1` has degree `2`. -/
theorem eq_universalRankTwo {S : GradedFrobeniusSystem UniversalRing 2}
    (hS : S.toSystem = universalRankTwo.toSystem) (hh : universalH ∈ S.ringGrading 2)
    (ht : universalT ∈ S.ringGrading 4) {x : S.toSystem} (hx : x ∈ S.grading 2)
    (h1 : Coalgebra.counit (R := UniversalRing) x = 1)
    (h2 : x * x = universalH • x + universalT • 1) : S = universalRankTwo := by
  obtain ⟨F, hF, 𝒜, ℬ, g1, g2, g3, g4, g5, g6, g7⟩ := S
  subst hS
  let y : QuadraticAlgebra UniversalRing universalT universalH := x
  have hy : y = ω := by
    have him : y.im = 1 := h1
    have h2' : y * y = universalH • y + universalT • 1 := h2
    have := congrArg QuadraticAlgebra.im h2'
    simp [him] at this
    exact QuadraticAlgebra.ext (by simpa using this) (by simpa using him)
  have e : ∀ i (r : UniversalRing), r ∈ 𝒜 i →
      algebraMap UniversalRing (QuadraticAlgebra UniversalRing universalT universalH) r ∈ ℬ i :=
    fun i r hr => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact add_zero i ▸ g5 hr g3.one_mem
  obtain rfl : 𝒜 = fun n => (universalGrading n).toAddSubgroup :=
    funext fun n => Checks.UniversalGradings.eq_universalGrading g2 hh ht n
  obtain rfl : ℬ = fun n => (universalAlgebraGrading n).toAddSubgroup :=
    funext fun n => @Checks.UniversalGradings.eq_universalAlgebraGrading
      isInternal_universalAlgebraGrading_addSubgroup ℬ g3 g4 (e _ _ hh) (e _ _ ht) (hy ▸ hx) n
  rfl

/-- Property. `F₅` is universal: for two elements of a commutative ring exactly one homomorphism
takes `h` and `t` to them, and along it `F₅` becomes their system. -/
theorem universal_baseChange {S : Type} [CommRing S] (h t : S) :
    ∃! ψ : UniversalRing →+* S, ψ universalH = h ∧ ψ universalT = t ∧
      Nonempty (universalRankTwo.toSystem.baseChange ψ ≅ rankTwoFrobenius h t) := by
  obtain ⟨⟨ψ, hψ, hu⟩, hb⟩ := RankTwoFrobeniusSanity.universal_parameters h t
  exact ⟨ψ, ⟨hψ.1, hψ.2, hb ψ hψ.1 hψ.2⟩, fun φ hφ => hu φ ⟨hφ.1, hφ.2.1⟩⟩

/-- Give-back. Forgetting the gradings leaves the system of the parameters `h` and `t`. -/
theorem universal_toSystem :
    universalRankTwo.toSystem = rankTwoFrobenius universalH universalT :=
  rfl

/-- Non-example. A system of degree `0` has no element of degree `2` and trace `1`, as `F₅`
has. -/
theorem not_degree_zero (S : GradedFrobeniusSystem.{0, 0} UniversalRing 0) (x : S.toSystem.carrier)
    (hx : x ∈ S.grading 2) : Coalgebra.counit (R := UniversalRing) x ≠ 1 := fun h1 =>
  absurd (degree_eq S hx h1) (by norm_num)

open CategoryTheory in
/-- Example. The algebra of a circle over a field, with its quantum degrees `q` read as `1 - q`, is
a graded system of degree two: `1` has degree `0` and `ε` has degree `2`. -/
theorem exists_iso_gradedFrobeniusAlgebra (k : Type u) [Field k] :
    ∃ (S : GradedFrobeniusSystem.{u, u} k 2) (e : S.toSystem ≅ (gradedFrobeniusAlgebra k).1),
      ∀ n a, a ∈ S.grading n ↔ e.hom a ∈ (gradedFrobeniusAlgebra k).2.1 (1 - n) :=
  ⟨SharedLemmasB.CircleAlgebraGrading.circleSystem k, Iso.refl _, fun _ _ => Iff.rfl⟩

end UniversalSystemSanity

end KhovanovB
