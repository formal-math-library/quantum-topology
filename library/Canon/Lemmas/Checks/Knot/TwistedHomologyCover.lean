/-
The twisted homology of the cover of a character, from the twisted chains of the base.
-/
import Canon.Lemmas.CassonGordon.Twisted.CoverChains
import Canon.Lemmas.CWComplex.CoverGluing
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Homology
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual

/-!
# The twisted homology of the cover of a character

Let `Y` be the cover of `W` that belongs to a character in `ℤ/m × ℤ`.  The twisted homology group of
`Y` is the tensor product of `H₂(Y; ℂ)` with `ℂ(t)` over the group ring.  The image of a chain of
`Y` is a twisted chain of `W`, and this gives an isomorphism of the twisted homology group with the
homology of the twisted chains of `W`, over `ℂ(t)`.

## Main results

* `Checks.TwistedIntersection.exists_twistedHomologyEquiv`
-/

open AlgebraicTopology CategoryTheory TopManifold SingularSimplex Simplicial Opposite
open scoped AddMonoidAlgebra LaurentPolynomial TensorProduct
open Knot.IsTwistedIntersectionMatrix (monomial monomial_add monomial_zero)
open Knot.CassonGordon

noncomputable section

namespace Checks.TwistedIntersection

/-- **Change of the ring in a tensor product.**  Let `R → L` be a surjective homomorphism and `h` a
semilinear map of an `R`-module to an `L`-module with a section `s`.  If `s ∘ h` is the
multiplication by an element with image `1`, the two modules have the same tensor product with every
`L`-algebra. -/
theorem exists_tensorEquiv_of_section {R L K H N : Type*} [CommRing R] [CommRing L] [CommRing K]
    [Algebra R K] [Algebra L K] [AddCommGroup H] [Module R H] [AddCommGroup N] [Module L N]
    (f : R →+* L) (hf : Function.Surjective f) (hK : ∀ r, algebraMap R K r = algebraMap L K (f r))
    (h : H →ₛₗ[f] N) (s : N → H) (hs : ∀ n, h (s n) = n) {ε : R} (hε : f ε = 1)
    (hsh : ∀ x, s (h x) = ε • x) :
    ∃ Θ : K ⊗[R] H ≃ₗ[K] K ⊗[L] N, ∀ k x, Θ (k ⊗ₜ x) = k ⊗ₜ h x := by
  let : Algebra R L := f.toAlgebra
  let : Module R N := Module.compHom N f
  have : IsScalarTower R L K := .of_algebraMap_eq hK
  have : IsScalarTower R L N := ⟨fun r l n => mul_smul (f r) l n⟩
  have hεs : ∀ n, ε • s n = s n := fun n => by rw [← hsh, hs]
  have hεK : ∀ k : K, ε • k = k := fun k => by
    rw [Algebra.smul_def, hK, hε, map_one, one_mul]
  let h' : H →ₗ[R] N := { h with map_smul' := fun r x => map_smulₛₗ h r x }
  let s' : N →ₗ[R] H :=
    { toFun := s
      map_add' := fun n n' => by
        rw [← hεs n, ← hεs n', ← smul_add, ← hsh, map_add, hs, hs]
      map_smul' := fun r n => by
        rw [RingHom.id_apply, ← hεs n, smul_comm, ← hsh, map_smulₛₗ, hs]
        rfl }
  have : TensorProduct.CompatibleSMul R L K N := .of_algebraMap_surjective _ _ hf
  let A : K ⊗[R] H →ₗ[K] K ⊗[R] N := TensorProduct.AlgebraTensorModule.map LinearMap.id h'
  let B : K ⊗[R] N →ₗ[K] K ⊗[R] H := TensorProduct.AlgebraTensorModule.map LinearMap.id s'
  let e : K ⊗[R] H ≃ₗ[K] K ⊗[R] N := LinearEquiv.ofLinearMap A B
    (TensorProduct.AlgebraTensorModule.ext fun k n => by
      simp only [A, B, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        LinearMap.id_apply]
      exact congrArg (k ⊗ₜ[R] ·) (hs n))
    (TensorProduct.AlgebraTensorModule.ext fun k x => by
      simp only [A, B, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        LinearMap.id_apply]
      change k ⊗ₜ[R] s (h x) = _
      rw [hsh, ← TensorProduct.smul_tmul, hεK])
  exact ⟨e.trans (TensorProduct.equivOfCompatibleSMul R L K K N).symm, fun k x => rfl⟩

variable {m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary of complex chains is the differential of the singular chain complex. -/
theorem complexBoundary_singularChainLinearEquivFinsupp (n : ℕ)
    (x : (singularChainComplexB ℂ Y).X (n + 1)) :
    complexBoundary (n + 1) (singularChainLinearEquivFinsupp ℂ Y (n + 1) x) =
      singularChainLinearEquivFinsupp ℂ Y n (((singularChainComplexB ℂ Y).d (n + 1) n).hom x) := by
  have key : complexBoundary (n + 1) ∘ₗ (singularChainLinearEquivFinsupp ℂ Y (n + 1)).toLinearMap =
      (singularChainLinearEquivFinsupp ℂ Y n).toLinearMap ∘ₗ
        ((singularChainComplexB ℂ Y).d (n + 1) n).hom := by
    refine singularChain_linearMap_ext ℂ fun σ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, d_singularSimplexChain, map_sum,
      map_zsmul, singularChainLinearEquivFinsupp_singularSimplexChain]
    rw [complexBoundary, Finsupp.linearCombination_single, one_smul,
      singularChainBoundary_single_succ]
    simp [complexChain_single]
  exact LinearMap.congr_fun key x

variable (Y) in
/-- The classes of the complex cycles are all of `H₂(Y; ℂ)`, and two cycles have one class when
their difference is a boundary. -/
theorem exists_complexClass : ∃ q : LinearMap.ker (complexBoundary (E := Y) 2) →ₗ[ℂ]
    (singularChainComplexB ℂ Y).homology 2, Function.Surjective q ∧
      (∀ c, q c = cycleClass ℂ (singularChainComplexB ℂ Y) 2
        ((singularChainLinearEquivFinsupp ℂ Y 2).symm c.1)) ∧
      ∀ c d, q c = q d ↔ ∃ w, complexBoundary 3 w = c.1 - d.1 := by
  let K := singularChainComplexB ℂ Y
  let e := singularChainLinearEquivFinsupp ℂ Y
  have hcyc : ∀ c : LinearMap.ker (complexBoundary (E := Y) 2), IsCycle ℂ K 2 ((e 2).symm c.1) :=
    fun c => by
      refine (isCycle_succ_iff ℂ 1 _).2 ((e 1).injective ?_)
      rw [← complexBoundary_singularChainLinearEquivFinsupp, LinearEquiv.apply_symm_apply, map_zero]
      exact c.2
  let ι : LinearMap.ker (complexBoundary (E := Y) 2) →ₗ[ℂ] LinearMap.ker (K.sc 2).g.hom :=
    LinearMap.codRestrict _ ((e 2).symm.toLinearMap ∘ₗ Submodule.subtype _) fun c => hcyc c
  let q := (K.homologyπ 2).hom ∘ₗ (K.sc 2).moduleCatCyclesIso.inv.hom ∘ₗ ι
  have hq : ∀ c, q c = cycleClass ℂ K 2 ((e 2).symm c.1) := fun c =>
    (cycleClass_of_isCycle ℂ 2 _ (hcyc c)).symm
  refine ⟨q, fun x => ?_, hq, fun c d => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := exists_cycleClass ℂ 2 x
    refine ⟨⟨e 2 y, ?_⟩, (hq _).trans (by rw [LinearEquiv.symm_apply_apply])⟩
    rw [LinearMap.mem_ker, complexBoundary_singularChainLinearEquivFinsupp,
      (isCycle_succ_iff ℂ 1 y).1 hy, map_zero]
  · rw [hq, hq, ← sub_eq_zero, ← cycleClass_sub ℂ 2 _ _ (hcyc c) (hcyc d), ← map_sub]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℂ 2 _
        (by rw [map_sub]; exact (hcyc c).sub ℂ 2 (hcyc d)) h
      refine ⟨e 3 y, ?_⟩
      rw [complexBoundary_singularChainLinearEquivFinsupp, hy, LinearEquiv.apply_symm_apply]
    · rintro ⟨w, hw⟩
      rw [← hw, ← LinearEquiv.apply_symm_apply (e 3) w,
        complexBoundary_singularChainLinearEquivFinsupp, LinearEquiv.symm_apply_apply]
      exact cycleClass_d ℂ 2 _

variable (m) in
/-- The homomorphism from the group ring of `ℤ/m × ℤ` to the Laurent polynomials. -/
def groupRingToLaurent : ℂ[ZMod m × ℤ] →ₐ[ℂ] ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.lift ℂ _ _
    { toFun g := monomial g.toAdd
      map_one' := by rw [toAdd_one, monomial_zero]
      map_mul' g h := by rw [toAdd_mul, monomial_add] }

/-- The image of a multiple of an element of the group. -/
theorem groupRingToLaurent_single (g : ZMod m × ℤ) (r : ℂ) :
    groupRingToLaurent m (.single g r) = r • monomial g :=
  AddMonoidAlgebra.lift_single ..

/-- Every Laurent polynomial is the image of an element of the group ring. -/
theorem groupRingToLaurent_surjective : Function.Surjective (groupRingToLaurent m) := fun f => by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨y, rfl⟩ := hg
    exact ⟨x + y, map_add _ _ _⟩
  | C_mul_T n r =>
    refine ⟨.single (0, n) r, ?_⟩
    rw [groupRingToLaurent_single, monomial]
    simp [LaurentPolynomial.smul_eq_C_mul]

variable {a : singularCochain X (ZMod m × ℤ) 1} {p : C(Y, X)} {b : Y → ZMod m × ℤ}

/-- The image of a multiple of a simplex. -/
theorem complexCoverMap_single {n : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (r : ℂ) :
    complexCoverMap p b n (Finsupp.single τ r) = r • Finsupp.single (singularSimplexMap n p τ)
      (monomial (b (toMap τ (stdSimplex.vertex 0)))) := by
  rw [complexCoverMap, Finsupp.linearCombination_single, coverMap, pushTwisted_single, one_smul]

/-- The complex map of the cover commutes with the boundaries. -/
theorem twistedBoundary_complexCoverMap (hb : IsCocycleCover a p b) (n : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ →₀ ℂ) :
    twistedBoundary (multiplier a) n (complexCoverMap p b n c) =
      complexCoverMap p b (n - 1) (complexBoundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single τ r =>
    have h1 : complexCoverMap p b n (Finsupp.single τ r) =
        r • coverMap p b n (Finsupp.single τ 1) :=
      Finsupp.linearCombination_single ..
    have h2 : complexBoundary n (Finsupp.single τ r) =
        r • complexChain (singularChainBoundary Y n (Finsupp.single τ 1)) :=
      Finsupp.linearCombination_single ..
    rw [h1, h2, LinearMap.map_smul_of_tower, map_smul, complexCoverMap_complexChain,
      twistedBoundary_coverMap hb]

variable [AddAction (ZMod m × ℤ) Y] [ContinuousConstVAdd (ZMod m × ℤ) Y]

/-- The translation by an element of the group. -/
abbrev shift (g : ZMod m × ℤ) : C(Y, Y) :=
  ⟨(g +ᵥ ·), continuous_const_vadd g⟩

/-- The map of `H₂(Y; R)` that the translation by `g` induces. -/
def translate (R : Type) [CommRing R] (g : ZMod m × ℤ) :
    (singularChainComplexB R Y).homology 2 →ₗ[R] (singularChainComplexB R Y).homology 2 :=
  (HomologicalComplex.homologyMap (singularChainMap R (shift g)) 2).hom

/-- The translates of a simplex are the lifts of its image. -/
theorem singularSimplexMap_shift (hb : IsCocycleCover a p b) (hpg : ∀ (g : ZMod m × ℤ) y,
    p (g +ᵥ y) = p y) (hbg : ∀ (g : ZMod m × ℤ) y, b (g +ᵥ y) = g + b y) {n : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (g : ZMod m × ℤ) :
    singularSimplexMap n (shift g) τ = hb.liftSimplex (singularSimplexMap n p τ)
      (g + b (toMap τ (stdSimplex.vertex 0))) :=
  (hb.lift n _ _).choose_spec.2 _ ⟨ext_toMap fun t => hpg g (toMap τ t), hbg g _⟩

/-- The average of the lifts of the image of a chain is the average of its translates. -/
theorem averageLift_complexCoverMap [NeZero m] (hb : IsCocycleCover a p b)
    (hpg : ∀ (g : ZMod m × ℤ) y, p (g +ᵥ y) = p y)
    (hbg : ∀ (g : ZMod m × ℤ) y, b (g +ᵥ y) = g + b y) {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ →₀ ℂ) :
    hb.averageLift n (complexCoverMap p b n c) = ∑ j : ZMod m,
      ((m : ℂ)⁻¹ * ZMod.stdAddChar (-j)) •
        Finsupp.mapDomain (singularSimplexMap n (shift (j, 0))) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, Finsupp.mapDomain_add, smul_add,
      Finset.sum_add_distrib]
  | single τ r =>
    rw [complexCoverMap, Finsupp.linearCombination_single, coverMap, pushTwisted_single, one_smul,
      map_smul, monomial_eq, ← Finsupp.smul_single, map_smul, hb.averageLift_single,
      Finset.smul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.subRight (b (toMap τ (stdSimplex.vertex 0))).1) _ _ fun j => ?_
    have hj : (j - (b (toMap τ (stdSimplex.vertex 0))).1, (0 : ℤ)) +
        b (toMap τ (stdSimplex.vertex 0)) = (j, (b (toMap τ (stdSimplex.vertex 0))).2) :=
      Prod.ext (sub_add_cancel _ _) (zero_add _)
    rw [Finsupp.mapDomain_single, singularSimplexMap_shift hb hpg hbg, Equiv.subRight_apply, hj,
      neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, smul_smul, smul_smul, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
    congr 1
    ring

/-- The image of a translate. -/
theorem complexCoverMap_mapDomain_shift (hpg : ∀ (g : ZMod m × ℤ) y, p (g +ᵥ y) = p y)
    (hbg : ∀ (g : ZMod m × ℤ) y, b (g +ᵥ y) = g + b y) {n : ℕ} (g : ZMod m × ℤ)
    (c : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ →₀ ℂ) :
    complexCoverMap p b n (Finsupp.mapDomain (singularSimplexMap n (shift g)) c) =
      monomial g • complexCoverMap p b n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, smul_add]
  | single τ r =>
    rw [Finsupp.mapDomain_single, complexCoverMap_single, complexCoverMap_single, smul_comm,
      Finsupp.smul_single (monomial g), smul_eq_mul, ← monomial_add,
      show singularSimplexMap n p (singularSimplexMap n (shift g) τ) = singularSimplexMap n p τ from
        ext_toMap fun t => hpg g (toMap τ t)]
    exact congrArg (fun x => r • Finsupp.single _ (monomial x)) (hbg g _)

/-- The translate of the class of a complex cycle. -/
theorem exists_translate_eq {q : LinearMap.ker (complexBoundary (E := Y) 2) →ₗ[ℂ]
    (singularChainComplexB ℂ Y).homology 2}
    (hqc : ∀ c, q c = cycleClass ℂ (singularChainComplexB ℂ Y) 2
      ((singularChainLinearEquivFinsupp ℂ Y 2).symm c.1)) (g : ZMod m × ℤ)
    (c : LinearMap.ker (complexBoundary (E := Y) 2)) :
    ∃ h, translate ℂ g (q c) =
      q ⟨Finsupp.mapDomain (singularSimplexMap 2 (shift g)) c.1, h⟩ := by
  let K := singularChainComplexB ℂ Y
  let e := singularChainLinearEquivFinsupp ℂ Y
  have hc : IsCycle ℂ K 2 ((e 2).symm c.1) := by
    refine (isCycle_succ_iff ℂ 1 _).2 ((e 1).injective ?_)
    rw [← complexBoundary_singularChainLinearEquivFinsupp, LinearEquiv.apply_symm_apply, map_zero]
    exact c.2
  have he : e 2 (((singularChainMap ℂ (shift (Y := Y) g)).f 2).hom ((e 2).symm c.1)) =
      Finsupp.mapDomain (singularSimplexMap 2 (shift g)) c.1 := by
    rw [singularChainLinearEquivFinsupp_singularChainMap, LinearEquiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · rw [← he, LinearMap.mem_ker, complexBoundary_singularChainLinearEquivFinsupp,
      (isCycle_succ_iff ℂ 1 _).1 (isCycle_map ℂ _ 2 _ hc), map_zero]
  · rw [hqc, hqc, (LinearEquiv.symm_apply_eq (e 2)).2 he.symm]
    exact homologyMap_cycleClass ℂ _ 2 _ hc

/-- The map from `H₂(Y; ℂ)` to the homology of the twisted chains of the base is equivariant.  It
has a section, and the composite on `H₂(Y; ℂ)` is a weighted average of the translations by `ℤ/m`.
-/
theorem exists_homologyMap [NeZero m] (hb : IsCocycleCover a p b)
    (hpg : ∀ (g : ZMod m × ℤ) y, p (g +ᵥ y) = p y)
    (hbg : ∀ (g : ZMod m × ℤ) y, b (g +ᵥ y) = g + b y) :
    ∃ (h : (singularChainComplexB ℂ Y).homology 2 →ₗ[ℂ] FarTopology.CG.Anchor.TwistedHomology a)
      (s : FarTopology.CG.Anchor.TwistedHomology a → (singularChainComplexB ℂ Y).homology 2),
      (∀ (g : ZMod m × ℤ) x, h (translate ℂ g x) = monomial g • h x) ∧ (∀ n, h (s n) = n) ∧
      (∀ x, s (h x) = ∑ j : ZMod m, ((m : ℂ)⁻¹ * ZMod.stdAddChar (-j)) • translate ℂ (j, 0) x) ∧
      ∀ c : singularChain Y 2, singularChainBoundary Y 2 c = 0 →
        ∃ h', h (homologyChangeCoeff (Int.castRingHom ℂ) Y 2 (MixedLemmas.chainClass c)) =
          Submodule.Subquotient.mk (x := coverMap p b 2 c) h' := by
  obtain ⟨q, hq, hqc, hq0⟩ := exists_complexClass Y
  let F : LinearMap.ker (complexBoundary (E := Y) 2) →ₗ[ℂ]
      FarTopology.CG.Anchor.TwistedHomology a :=
    { toFun := fun c => Submodule.Subquotient.mk (x := complexCoverMap p b 2 c.1) (by
        rw [LinearMap.mem_ker, twistedBoundary_complexCoverMap hb, c.2, map_zero])
      map_add' := fun c d => congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _))
      map_smul' := fun r c => congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ _ _)) }
  have hF : ∀ c d, q c = q d → F c = F d := fun c d hcd => by
    obtain ⟨w, hw⟩ := (hq0 c d).1 hcd
    refine (Submodule.Subquotient.mk_eq_mk_iff _ _).2 ⟨complexCoverMap p b 3 w, ?_⟩
    rw [twistedBoundary_complexCoverMap hb, hw, map_sub]
  obtain ⟨h, hh⟩ : ∃ h : (singularChainComplexB ℂ Y).homology 2 →ₗ[ℂ]
      FarTopology.CG.Anchor.TwistedHomology a, ∀ c, h (q c) = F c := by
    choose r hr using hq
    exact ⟨{  toFun := fun x => F (r x)
              map_add' := fun x y => by
                rw [← map_add]
                exact hF _ _ (by rw [map_add, hr, hr, hr])
              map_smul' := fun k x => by
                rw [← map_smul]
                exact hF _ _ (by rw [map_smul, hr, hr, RingHom.id_apply]) }, fun c => hF _ _ (hr _)⟩
  have hlift : ∀ {w}, twistedBoundary (multiplier a) 2 w = 0 →
      complexBoundary 2 (hb.averageLift 2 w) = 0 := fun {w} hw => by
    rw [hb.complexBoundary_averageLift, hw, map_zero]
  choose w hw hwn using Submodule.Subquotient.exists_mk
    (Z := LinearMap.ker (twistedBoundary (multiplier a) 2))
    (B := LinearMap.range (twistedBoundary (multiplier a) 3))
  refine ⟨h, fun n => q ⟨hb.averageLift 2 (w n), hlift (hw n)⟩, fun g x => ?_, fun n => ?_,
    fun x => ?_, fun c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := hq x
    obtain ⟨h1, h2⟩ := exists_translate_eq hqc g c
    rw [h2, hh, hh]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (complexCoverMap_mapDomain_shift hpg hbg g c.1))
  · rw [hh]
    refine Eq.trans ?_ (hwn n)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hb.complexCoverMap_averageLift (w n)))
  · obtain ⟨c, rfl⟩ := hq x
    have hd : ∀ j : ZMod m, ∃ d : LinearMap.ker (complexBoundary (E := Y) 2),
        d.1 = Finsupp.mapDomain (singularSimplexMap 2 (shift (j, 0))) c.1 ∧
          translate ℂ (j, 0) (q c) = q d := fun j =>
      have ⟨h1, h2⟩ := exists_translate_eq hqc (j, 0) c
      ⟨_, rfl, h2⟩
    choose d hd1 hd2 using hd
    simp only [hd2, ← map_smul, ← map_sum]
    refine (hq0 _ _).2 ?_
    obtain ⟨v, hv⟩ := (Submodule.Subquotient.mk_eq_mk_iff (hw (h (q c))) _).1
      ((hwn (h (q c))).trans (hh c))
    refine ⟨hb.averageLift 3 v, ?_⟩
    rw [hb.complexBoundary_averageLift, hv, map_sub, averageLift_complexCoverMap hb hpg hbg,
      Submodule.coe_sum]
    simp only [Submodule.coe_smul, hd1]
  · have hc' : complexBoundary 2 (complexChain c) = 0 := by
      rw [complexBoundary_complexChain, hc, map_zero]
    have hcyc := isCycle_singularChainLinearEquivFinsupp_symm c hc
    have h1 : homologyChangeCoeff (Int.castRingHom ℂ) Y 2 (MixedLemmas.chainClass c) =
        q ⟨complexChain c, hc'⟩ := by
      rw [hqc]
      refine (homologyChangeCoeff_cycleClass (Int.castRingHom ℂ) _ hcyc).trans ?_
      refine congrArg (fun x => cycleClass ℂ (singularChainComplexB ℂ Y) 2
        ((singularChainLinearEquivFinsupp ℂ Y 2).symm x)) (Finsupp.ext fun τ => ?_)
      exact congrArg (fun x : singularChain Y 2 => (x τ : ℂ))
        ((singularChainLinearEquivFinsupp ℤ Y 2).apply_symm_apply c)
    rw [h1, hh]
    have h2 : coverMap p b 2 c ∈ LinearMap.ker (twistedBoundary (multiplier a) 2) := by
      rw [LinearMap.mem_ker, twistedBoundary_coverMap hb, hc, map_zero]
    exact ⟨h2, congrArg Submodule.Quotient.mk (Subtype.ext (complexCoverMap_complexChain c))⟩

/-- **The twisted homology group of the cover** of a character is the homology of the twisted chains
of the base.  The classes of the cover go onto those of the base, and the class of a cycle of the
cover goes to the class of its image. -/
theorem exists_twistedHomologyEquiv [NeZero m] (hb : IsCocycleCover a p b)
    (hpg : ∀ (g : ZMod m × ℤ) y, p (g +ᵥ y) = p y)
    (hbg : ∀ (g : ZMod m × ℤ) y, b (g +ᵥ y) = g + b y) {K : Type*} [CommRing K]
    [Algebra ℂ[T;T⁻¹] K] [Algebra ℂ[ZMod m × ℤ] K]
    [Module ℂ[ZMod m × ℤ] ((singularChainComplexB ℂ Y).homology 2)]
    (hK : ∀ (g : ZMod m × ℤ) (r : ℂ), algebraMap ℂ[ZMod m × ℤ] K (.single g r) =
      algebraMap ℂ[T;T⁻¹] K (r • monomial g))
    (hY : ∀ (g : ZMod m × ℤ) (r : ℂ) (x : (singularChainComplexB ℂ Y).homology 2),
      (.single g r : ℂ[ZMod m × ℤ]) • x = r • translate ℂ g x) :
    ∃ (Θ : K ⊗[ℂ[ZMod m × ℤ]] (singularChainComplexB ℂ Y).homology 2 ≃ₗ[K]
        K ⊗[ℂ[T;T⁻¹]] FarTopology.CG.Anchor.TwistedHomology a)
      (h : (singularChainComplexB ℂ Y).homology 2 → FarTopology.CG.Anchor.TwistedHomology a),
      h.Surjective ∧ (∀ x, Θ (1 ⊗ₜ x) = 1 ⊗ₜ h x) ∧
        ∀ c : singularChain Y 2, singularChainBoundary Y 2 c = 0 →
          ∃ hc, h (homologyChangeCoeff (Int.castRingHom ℂ) Y 2 (MixedLemmas.chainClass c)) =
            Submodule.Subquotient.mk (x := coverMap p b 2 c) hc := by
  obtain ⟨h, s, h1, h2, h3, h4⟩ := exists_homologyMap hb hpg hbg
  let h' : (singularChainComplexB ℂ Y).homology 2 →ₛₗ[(groupRingToLaurent m).toRingHom]
      FarTopology.CG.Anchor.TwistedHomology a :=
    { toFun := h
      map_add' := map_add h
      map_smul' := fun r x => by
        induction r using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f g hf hg => rw [add_smul, map_add, map_add, hf, hg, add_smul]
        | single g k =>
          rw [hY, map_smul, h1]
          change _ = groupRingToLaurent m (.single g k) • _
          rw [groupRingToLaurent_single, smul_assoc] }
  obtain ⟨Θ, hΘ⟩ := exists_tensorEquiv_of_section (K := K)
    (groupRingToLaurent m).toRingHom groupRingToLaurent_surjective
    (fun r => by
      induction r using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
      | single g k => exact (hK g k).trans (congrArg _ (groupRingToLaurent_single g k).symm))
    h' s h2 (ε := ∑ j : ZMod m, .single (j, 0) ((m : ℂ)⁻¹ * ZMod.stdAddChar (-j))) (by
        change groupRingToLaurent m _ = 1
        have h0 : ∀ j : ZMod m, groupRingToLaurent m (.single (j, (0 : ℤ))
            ((m : ℂ)⁻¹ * ZMod.stdAddChar (-j))) = (m : ℂ)⁻¹ • 1 := fun j => by
          rw [groupRingToLaurent_single, monomial_eq, smul_smul, mul_assoc,
            ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one,
            LaurentPolynomial.T_zero]
        rw [map_sum, Finset.sum_congr rfl fun j _ => h0 j, Finset.sum_const, Finset.card_univ,
          ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne m)), one_smul])
    (fun x => by
      rw [Finset.sum_smul]
      simp only [hY]
      exact h3 x)
  exact ⟨Θ, h, fun n => ⟨s n, h2 n⟩, hΘ 1, h4⟩

end Checks.TwistedIntersection
