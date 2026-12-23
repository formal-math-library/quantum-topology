import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.Lemmas.ComplementaryLemmas.Hamiltonian.SymplecticComposites
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Contraction
import Canon.Lemmas.Hamiltonian.PlaneSubalgebras
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Examples
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Identity
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Leaves
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReducedComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Smooth
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Trinion
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Canon.FurtherTheorems.MooreTachikawa.Basic
import Mathlib.Algebra.DualNumber

/-!
# Tests for symplectic correspondences

Correspondences are the Hamiltonian varieties of two groups with finitely many symplectic leaves,
among them all smooth ones.  Composition over reductive groups exists, is associative and has the
cotangent bundles as identities.  The main examples are the symplectic plane, on which a torus acts,
and the trinion `ℂ² ⊗ ℂ² ⊗ ℂ²` of `SL₂`.
-/

noncomputable section

namespace MooreTachikawaSanity

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness GarsideBaxter.MooreTachikawa
open FurtherTheorems.MooreTachikawa Correspondence
open LaurentPolynomial (T)

variable {G H K L : ComplexAlgebraicGroup}

/-! ### Scalings -/

/-- The coordinates of the symplectic plane can be scaled with weights `a` and `b` exactly when
these add up to two. -/
theorem exists_scaling_iff (a b : ℤ) :
    (∃ s : Scaling planePoisson, s.coaction = weightComodule (planeWeight a b)) ↔ a + b = 2 := by
  refine ⟨fun ⟨s, hs⟩ ↦ weights_add_eq fun t ↦ ?_, fun h ↦
    (exists_planeScaling h).imp fun _ ↦ And.left⟩
  have h := s.scale_bracket t (X 0) (X 1)
  rwa [hs, formAction_weightComodule, formAction_weightComodule, formAction_weightComodule] at h

/-! ### Isomorphisms -/

/-- A symplectic isomorphism that commutes with both groups and with the scalings is an isomorphism
of correspondences: it respects the moment maps by itself. -/
theorem isIsomorphism_iff {X Y : Correspondence G H} {e : X.carrier ≃ₐ[ℂ] Y.carrier} :
    IsIsomorphism X Y e ↔
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ g a, e (X.source.act g a) = Y.source.act g (e a)) ∧
      (∀ h a, e (X.target.act h a) = Y.target.act h (e a)) ∧
      ∀ t a, e (X.scaling.act t a) = Y.scaling.act t (e a) :=
  have := Y.isSymplectic.finiteType
  have := Y.isSymplectic.isReduced
  ⟨fun h ↦ ⟨h.bracket, h.source_act, h.target_act, h.scaling_act⟩, fun ⟨hb, hs, ht, hc⟩ ↦
    ⟨hb, hs, ht, map_comoment_eq Y.isHolonomic hb hs hc X.scale_source_comoment
      Y.scale_source_comoment, map_comoment_eq Y.isHolonomic hb ht hc X.scale_target_comoment
        Y.scale_target_comoment, hc⟩⟩

/-- Correspondences are isomorphic exactly when their Hamiltonian varieties are. -/
theorem isomorphic_toVariety_iff {X Y : Correspondence G H} :
    X.toVariety.Isomorphic Y.toVariety ↔ X.Isomorphic Y := by
  constructor
  · rintro ⟨e, hb, ha, hm, hs⟩
    exact ⟨e, hb, ha (.inl ()), ha (.inr ()), hm (.inl ()), hm (.inr ()), hs ⟨⟩⟩
  · rintro ⟨e, he⟩
    exact ⟨e, he.bracket, fun | .inl _ => he.source_act | .inr _ => he.target_act,
      fun | .inl _ => he.source_comoment | .inr _ => he.target_comoment, fun _ ↦ he.scaling_act⟩

/-- The scalings tell correspondences apart: those of weights `(1, 1)` and `(2, 0)` on the plane. -/
theorem exists_scalings_distinguished :
    ∃ (X Y : Correspondence multiplicativeGroup H) (e : X.carrier ≃ₐ[ℂ] Y.carrier),
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ g a, e (X.source.act g a) = Y.source.act g (e a)) ∧
      (∀ h a, e (X.target.act h a) = Y.target.act h (e a)) ∧
      (∀ ξ, e (X.source.comoment ξ) = Y.source.comoment ξ) ∧
      (∀ η, e (X.target.comoment η) = Y.target.comoment η) ∧ ¬ X.Isomorphic Y := by
  obtain ⟨s, -, hs, hc, hm⟩ := exists_planeScaling (a := 1) (b := 1) rfl
  obtain ⟨s', -, hs', hc', hm'⟩ := exists_planeScaling (a := 2) (b := 0) rfl
  refine ⟨.ofSource isHolonomic_plane planeAction H s hc hm,
    .ofSource isHolonomic_plane planeAction H s' hc' hm', AlgEquiv.refl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  rintro ⟨f, hf⟩
  have h := hf.scaling_act (scalingPoint (-1)) (X 0)
  rw [hs, hs', weightAct_X, scalingPoint_T] at h
  have hid : weightAct (planeWeight 2 0) (scalingPoint (-1)) = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun u ↦ by fin_cases u <;> simp [weightAct_X, scalingPoint_T]
  rw [hid] at h
  have h' : -f (X 0) = f (X 0) := by simpa using h
  exact X_ne_zero (R := ℂ) (0 : Fin 2)
    ((map_eq_zero_iff f f.injective).1 (self_eq_neg.1 h'.symm))

/-- An isomorphism respects the symplectic forms: doubling one coordinate of the plane is none. -/
theorem exists_stretch : ∃ (X : Correspondence G H) (e : X.carrier ≃ₐ[ℂ] X.carrier),
    (∀ g a, e (X.source.act g a) = X.source.act g (e a)) ∧
    (∀ h a, e (X.target.act h a) = X.target.act h (e a)) ∧
    (∀ ξ, e (X.source.comoment ξ) = X.source.comoment ξ) ∧
    (∀ η, e (X.target.comoment η) = X.target.comoment η) ∧
    (∀ t a, e (X.scaling.act t a) = X.scaling.act t (e a)) ∧ ¬ IsIsomorphism X X e := by
  obtain ⟨s, -, hs, -⟩ := exists_planeScaling (a := 1) (b := 1) rfl
  let f : ℂ → PoissonPlane.Plane ℂ →ₐ[ℂ] PoissonPlane.Plane ℂ := fun c ↦ aeval ![c • X 0, X 1]
  have hf : ∀ c d : ℂ, c * d = 1 → (f c).comp (f d) = AlgHom.id ℂ _ := fun c d h ↦
    MvPolynomial.algHom_ext fun u ↦ by
      fin_cases u <;> simp [f, smul_smul, mul_comm d, h]
  let e := AlgEquiv.ofAlgHom (f 2) (f 2⁻¹) (hf _ _ (by simp)) (hf _ _ (by simp))
  have key : ∀ t, (f 2).comp (weightAct (planeWeight 1 1) t) =
      (weightAct (planeWeight 1 1) t).comp (f 2) := fun t ↦ MvPolynomial.algHom_ext fun u ↦ by
    fin_cases u <;> simp [f, weightAct_X, smul_comm (2 : ℂ)]
  refine ⟨.ofSource isHolonomic_plane (.trivial planePoisson G) H s (fun t g x ↦ by simp)
    fun t ξ ↦ by simp, e, fun g a ↦ by simp, fun h a ↦ by simp, fun ξ ↦ by simp, fun η ↦ by simp,
    fun t a ↦ ?_, fun h ↦ ?_⟩
  · rw [hs, hs]
    exact DFunLike.congr_fun (key t) a
  · have h2 := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (0 : ℂ)) (h.bracket (X 0) (X 1))
    simp [e, f, PoissonPlane.planeBracket_apply] at h2

/-! ### Correspondences -/

/-- The correspondences are the symplectic Hamiltonian algebras of the two groups with finitely many
symplectic leaves. -/
theorem exists_toVariety_iff
    (V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) True) :
    (∃ X : Correspondence G H, X.toVariety = V) ↔ IsHolonomic V.poisson :=
  ⟨fun ⟨X, h⟩ ↦ h ▸ X.isHolonomic, ComplementaryLemmas.Hamiltonian.exists_toVariety V⟩

/-- A symplectic variety with a Hamiltonian action of two groups and a scaling that commutes with them
is exactly one correspondence when it has finitely many symplectic leaves, and none otherwise: moment
maps of the weight of the symplectic form exist and are unique. -/
theorem exists_isomorphic_iff
    {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)} {s : Scaling V.poisson}
    (hV : V.poisson.IsHolomorphicSymplecticVariety)
    (hs : ∀ t i g x, s.act t ((V.action i).act g x) = (V.action i).act g (s.act t x)) :
    (∃ X : Correspondence G H, ∀ Y : Correspondence G H,
      X.Isomorphic Y ↔ ∃ e, Y.IsModel V s e) ↔ IsHolonomic V.poisson := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨e, he⟩ := (hX X).1 X.isomorphic_refl
    exact X.isHolonomic.of_algEquiv e he.bracket
  · intro hP
    obtain ⟨X, e, he⟩ := exists_isModel hV hs hP
    refine ⟨X, fun Y ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨i.symm.trans e, ?_⟩, fun ⟨f, hf⟩ ↦
      ⟨e.trans f.symm, isIsomorphism_iff.2 ⟨fun a b ↦ f.symm_apply_eq.2 ?_,
        fun g a ↦ f.symm_apply_eq.2 ?_, fun h a ↦ f.symm_apply_eq.2 ?_,
        fun t a ↦ f.symm_apply_eq.2 ?_⟩⟩⟩⟩
    · refine ⟨i.forall_congr_right.1 fun a ↦ i.forall_congr_right.1 fun b ↦ ?_,
        fun g ↦ i.forall_congr_right.1 fun a ↦ ?_, fun h ↦ i.forall_congr_right.1 fun a ↦ ?_,
        fun t ↦ i.forall_congr_right.1 fun a ↦ ?_⟩
      · simp [← hi.bracket, he.bracket]
      · simp [← hi.source_act, he.source_act]
      · simp [← hi.target_act, he.target_act]
      · simp [← hi.scaling_act, he.scaling_act]
    · exact (he.bracket a b).trans (by simp [hf.bracket])
    · exact (he.source_act g a).trans (by simp [hf.source_act])
    · exact (he.target_act h a).trans (by simp [hf.target_act])
    · exact (he.scaling_act t a).trans (by simp [hf.scaling_act])

/-- Every smooth symplectic variety with such actions and scaling is exactly one correspondence. -/
theorem exists_isomorphic_iff_of_smooth
    {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)}
    [Algebra.Smooth ℂ V.carrier] {s : Scaling V.poisson}
    (hV : V.poisson.IsHolomorphicSymplecticVariety)
    (hs : ∀ t i g x, s.act t ((V.action i).act g x) = (V.action i).act g (s.act t x)) :
    ∃ X : Correspondence G H, ∀ Y : Correspondence G H, X.Isomorphic Y ↔ ∃ e, Y.IsModel V s e :=
  (exists_isomorphic_iff hV hs).2 (isHolonomic_of_isNondegenerateAt fun m _ ↦
    hV.nondegenerate m (Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ
      ⟨m, inferInstance⟩ (Algebra.smoothLocus_eq_univ.ge trivial)))

/-- No correspondence is a line: a symplectic variety has even dimension. -/
theorem not_exists_line : ¬ ∃ X : Correspondence G H, Nonempty (X.carrier ≃ₐ[ℂ] Polynomial ℂ) := by
  rintro ⟨X, ⟨e⟩⟩
  have := X.isSymplectic.isReduced
  have hx : ∀ p : Polynomial ℂ, X.poisson.bracket (e.symm p) (e.symm Polynomial.X) = 0 := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, add_zero]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', map_smul, map_smul,
        LinearMap.smul_apply, X.poisson.bracket_swap, map_pow]
      induction n with
      | zero => simp [(HamiltonianAction.bracket_one X.poisson _).2]
      | succ n ih =>
        rw [pow_succ, X.poisson.leibniz, X.poisson.bracket_self, mul_zero, add_zero,
          neg_mul_eq_neg_mul, ← smul_mul_assoc, ih, zero_mul]
  let D : Derivation ℂ X.carrier X.carrier :=
    Derivation.mk' (e.symm.toLinearMap ∘ₗ Polynomial.derivative ∘ₗ e.toLinearMap) fun a b ↦ by
      simp [Polynomial.derivative_mul, mul_comm, add_comm]
  have h : D (e.symm Polynomial.X) = 0 :=
    derivation_eq_zero_of_bracket_eq_zero X.isHolonomic (fun a ↦ e.symm_apply_apply a ▸ hx (e a)) D
  have h' : e.symm (Polynomial.derivative (e (e.symm Polynomial.X))) = 0 := h
  rw [e.apply_symm_apply, Polynomial.derivative_X] at h'
  exact one_ne_zero ((map_eq_zero_iff e.symm e.symm.injective).1 h')

/-- No correspondence is a doubled point. -/
theorem not_exists_dualNumber :
    ¬ ∃ X : Correspondence G H, Nonempty (X.carrier ≃ₐ[ℂ] DualNumber ℂ) := by
  rintro ⟨X, ⟨e⟩⟩
  have h : e.symm DualNumber.eps = 0 := X.isSymplectic.isReduced.eq_zero _
    ⟨2, by rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]⟩
  simpa using congrArg TrivSqZeroExt.snd ((map_eq_zero_iff e.symm e.symm.injective).1 h)

/-- No correspondence is the cuspidal cylinder with `{x, y} = y²`: its bracket vanishes on the
singular line, whose points are infinitely many symplectic leaves. -/
theorem not_exists_cusp : ¬ ∃ (X : Correspondence G H) (e : X.carrier ≃ₐ[ℂ] cuspAlgebra),
    ∀ a b, e (X.poisson.bracket a b) = cuspBracket.bracket (e a) (e b) := by
  rintro ⟨X, e, he⟩
  let K := AlgebraicClosure (FractionRing (Polynomial ℂ))
  let j : Polynomial ℂ →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ (Polynomial ℂ) K
  have hj : Function.Injective j := (algebraMap (FractionRing (Polynomial ℂ)) K).injective.comp
    (IsFractionRing.injective (Polynomial ℂ) (FractionRing (Polynomial ℂ)))
  let r : X.carrier →ₐ[ℂ] Polynomial ℂ :=
    ((aeval ![Polynomial.X, 0]).comp cuspAlgebra.val).comp e.toAlgHom
  have hmem := X.isHolonomic K (j.comp r) (j.toLinearMap ∘ₗ Polynomial.derivative ∘ₗ r.toLinearMap)
    (fun a b ↦ by simp [Polynomial.derivative_mul, mul_comm, add_comm]) fun a ha ↦ by
      have : r a = 0 := hj (ha.trans (map_zero j).symm)
      simp [this]
  have hr : ∀ a b, r (X.poisson.bracket a b) = 0 := fun a b ↦ by
    simp [r, he, cuspBracket, coe_restrictBracket, PoissonPlane.planeBracket_apply]
  rw [Submodule.span_eq_bot.2 (by
    rintro _ ⟨h, rfl⟩
    exact LinearMap.ext fun a ↦ by simp [hr]), Submodule.mem_bot] at hmem
  have h := LinearMap.congr_fun hmem (e.symm cuspX)
  simp [r, cuspX] at h

/-- Only finitely many points of a correspondence are symplectic leaves of their own. -/
theorem finite_pointLeaves (X : Correspondence G H) :
    {m : Ideal X.carrier | m.IsMaximal ∧ ∀ x y, X.poisson.bracket x y ∈ m}.Finite :=
  have := X.isSymplectic.finiteType
  finite_setOf_bracket_mem X.isHolonomic

/-- Permutations of a set by which points of the two groups act commute. -/
theorem commute_of_act {S : Type} (X : Correspondence G H) (e : X.carrier ≃ₐ[ℂ] (S → ℂ))
    (g : G.Point) (h : H.Point) (a b : Equiv.Perm S)
    (ha : ∀ x s, e (X.source.act g x) s = e x (a s))
    (hb : ∀ x s, e (X.target.act h x) s = e x (b s)) : Commute a b := by
  classical
  refine Equiv.ext fun s ↦ ?_
  have h1 := congrFun (congrArg e (X.act_comm g h (e.symm (Pi.single (b (a s)) 1)))) s
  rw [ha, hb, hb, ha, e.apply_symm_apply, Pi.single_eq_same] at h1
  by_contra hne
  exact one_ne_zero (h1.trans (Pi.single_eq_of_ne hne 1))

/-- The trinion of `SL₂`: three copies of the group act on the factors of `ℂ² ⊗ ℂ² ⊗ ℂ²`, one of them
from one side and two from the other, and the scaling multiplies all coordinates. -/
theorem exists_trinion : ∃ (X : Correspondence (ComplexAlgebraicGroup.specialLinear 2)
      (FurtherTheorems.MooreTachikawa.prodGroup (ComplexAlgebraicGroup.specialLinear 2)
        (ComplexAlgebraicGroup.specialLinear 2)))
    (e : X.carrier ≃ₐ[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ),
    (∀ a b, e (X.poisson.bracket a b) = pantsPoisson.bracket (e a) (e b)) ∧
    (∀ g a, e (X.source.act g a) = legAct 2 g (e a)) ∧
    (∀ p a, e (X.target.act p a) = legAct 0 (pointFst p) (legAct 1 (pointSnd p) (e a))) ∧
    ∀ t u, e (X.scaling.act t (e.symm (.X u))) = t (T 1) • .X u := by
  refine ⟨slTwoTrinion, AlgEquiv.refl, fun _ _ ↦ rfl, fun g a ↦ ?_, fun p a ↦ ?_, fun t u ↦ ?_⟩
  · exact DFunLike.congr_fun (legAction_act 2 g) a
  · exact (prodAction_act _ _ SlTwoTrinion.commutingActions p a).trans
      ((DFunLike.congr_fun (legAction_act 0 (pointFst p)) _).trans
        (congrArg (legAct 0 (pointFst p)) (DFunLike.congr_fun (legAction_act 1 (pointSnd p)) a)))
  · exact SlTwoTrinion.scaling_act t (SlTwoTrinion.var_mem u)

/-! ### Composition -/

/-- Over a reductive group correspondences compose, in one way up to isomorphism. -/
theorem exists_isComposite_iff (hH : IsReductive ℂ H.functions) (X : Correspondence G H)
    (Y : Correspondence H K) :
    ∃ Z : Correspondence G K, ∀ Z', X.IsComposite Y Z' ↔ Z.Isomorphic Z' := by
  obtain ⟨Z, hZ⟩ := X.exists_isComposite Y hH
  exact ⟨Z, fun Z' ↦ ⟨fun h ↦ hZ.isomorphic X.isomorphic_refl Y.isomorphic_refl h,
    hZ.of_isomorphic⟩⟩

/-- The symplectic quotient with its restriction map is unique up to a unique isomorphism. -/
theorem existsUnique_isIsomorphism {X : Correspondence G H} {Y : Correspondence H K}
    {Z Z' : Correspondence G K} {π : invariants X Y →ₐ[ℂ] Z.carrier}
    {π' : invariants X Y →ₐ[ℂ] Z'.carrier} (h : IsReduction X Y Z π)
    (h' : IsReduction X Y Z' π') :
    ∃! e : Z.carrier ≃ₐ[ℂ] Z'.carrier, IsIsomorphism Z Z' e ∧ ∀ z, e (π z) = π' z := by
  have hk : RingHom.ker π = RingHom.ker π' := Ideal.ext fun z ↦
    (h.eq_zero_iff z).trans (h'.eq_zero_iff z).symm
  let e : Z.carrier ≃ₐ[ℂ] Z'.carrier :=
    (Ideal.quotientKerAlgEquivOfSurjective h.surjective).symm.trans
      ((Ideal.quotientEquivAlgOfEq ℂ hk).trans
        (Ideal.quotientKerAlgEquivOfSurjective h'.surjective))
  have he : ∀ z, e (π z) = π' z := fun z ↦ by
    have : (Ideal.quotientKerAlgEquivOfSurjective h.surjective).symm (π z) =
        Ideal.Quotient.mk _ z := (AlgEquiv.symm_apply_eq _).2 rfl
    exact congrArg (fun u ↦ Ideal.quotientKerAlgEquivOfSurjective h'.surjective
      (Ideal.quotientEquivAlgOfEq ℂ hk u)) this
  have key : ∀ {x : X.carrier ⊗[ℂ] Y.carrier} {a : Z.carrier} {a' : Z'.carrier},
      (∃ r : invariants X Y, r.1 = x ∧ π r = a) → (∃ r : invariants X Y, r.1 = x ∧ π' r = a') →
        e a = a' := by
    rintro x _ _ ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩
    rw [he, Subtype.ext (hr.trans hr'.symm)]
  refine ⟨e, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, he⟩, fun f hf ↦ AlgEquiv.ext fun a ↦ ?_⟩
  · refine h.surjective.forall₂.2 fun z w ↦ ?_
    rw [he, he]
    exact key (h.bracket z w) (h'.bracket z w)
  · refine fun g ↦ h.surjective.forall.2 fun z ↦ ?_
    rw [he]
    exact key (h.source_act g z) (h'.source_act g z)
  · refine fun k ↦ h.surjective.forall.2 fun z ↦ ?_
    rw [he]
    exact key (h.target_act k z) (h'.target_act k z)
  · exact fun ξ ↦ key (h.source_comoment ξ) (h'.source_comoment ξ)
  · exact fun ζ ↦ key (h.target_comoment ζ) (h'.target_comoment ζ)
  · refine fun t ↦ h.surjective.forall.2 fun z ↦ ?_
    rw [he]
    exact key (h.scaling_act t z) (h'.scaling_act t z)
  · obtain ⟨z, rfl⟩ := h.surjective a
    rw [hf.2, he]

/-- Composition over reductive groups is associative. -/
theorem isComposite_assoc (hH : IsReductive ℂ H.functions) (hK : IsReductive ℂ K.functions)
    {X : Correspondence G H} {Y : Correspondence H K} {W : Correspondence K L}
    {U : Correspondence G K} {V : Correspondence H L} {P : Correspondence G L}
    (hU : X.IsComposite Y U) (hV : Y.IsComposite W V) : U.IsComposite W P ↔ X.IsComposite V P := by
  refine ⟨fun h ↦ hU.assoc hH hK hV h, fun h ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := U.exists_isComposite W hK
  exact hQ.of_isomorphic ((hU.assoc hH hK hV hQ).isomorphic X.isomorphic_refl V.isomorphic_refl h)

/-- The cotangent bundles of the groups are the identities of composition. -/
theorem isComposite_cotangent {C : Correspondence G G} {C' : Correspondence H H}
    (hC : C.IsCotangent) (hC' : C'.IsCotangent) (X : Correspondence G H) :
    C.IsComposite X X ∧ X.IsComposite C' X :=
  ⟨hC.isComposite_left X, hC'.isComposite_right X⟩

/-- The cotangent bundle of the torus composes with the symplectic plane, on which the torus acts
with a moment map that is not constant, to the plane. -/
theorem exists_cotangent_isComposite :
    ∃ C X : Correspondence multiplicativeGroup multiplicativeGroup, C.IsCotangent ∧
      C.IsComposite X X ∧ ∃ ξ x, X.poisson.bracket (X.source.comoment ξ) x ≠ 0 := by
  obtain ⟨C, hC⟩ := exists_isCotangent multiplicativeGroup
  obtain ⟨s, -, -, hc, hm⟩ := exists_planeScaling (a := 1) (b := 1) rfl
  refine ⟨C, .ofSource isHolonomic_plane planeAction _ s hc hm, hC, hC.isComposite_left _,
    tangent 1, X 0, fun h ↦ X_ne_zero (R := ℂ) (0 : Fin 2) ?_⟩
  rw [show planeAction.comoment (tangent 1) = planeComoment (tangent 1) from rfl,
    bracket_planeComoment, infinitesimal_X_zero, toForm_tangent] at h
  exact neg_eq_zero.1 ((neg_one_smul ℂ _).symm.trans h)

/-- The symplectic quotient of the plane by the torus is a point. -/
theorem bijective_algebraMap_of_plane {X : Correspondence G multiplicativeGroup}
    (e : X.carrier ≃ₐ[ℂ] ℂ) {Y : Correspondence multiplicativeGroup K}
    (f : Y.carrier ≃ₐ[ℂ] PoissonPlane.Plane ℂ) (hf : ∀ g a, f (Y.source.act g a) = planeAct g (f a))
    (hm : ∀ ξ, f (Y.source.comoment ξ) = planeComoment ξ) {Z : Correspondence G K}
    (h : X.IsComposite Y Z) : Function.Bijective (algebraMap ℂ Z.carrier) := by
  obtain ⟨π, h⟩ := h
  have hX : ∀ (F : X.carrier →ₐ[ℂ] X.carrier) a, F a = a := fun F a ↦ by
    obtain ⟨c, rfl⟩ := e.symm.surjective a
    rw [show e.symm c = algebraMap ℂ _ c from e.symm.commutes c, F.commutes]
  have hμ : ∀ ξ, X.target.comoment ξ = 0 := fun ξ ↦ by
    have h := X.scale_target_comoment (scalingPoint (Units.mk0 2 two_ne_zero)) ξ
    rw [hX, scalingPoint_T, ← sub_eq_zero, ← one_smul ℂ (X.target.comoment ξ), smul_smul,
      ← sub_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  let φ : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] PoissonPlane.Plane ℂ :=
    (Algebra.TensorProduct.congr e f).trans (Algebra.TensorProduct.lid ℂ _)
  have hφ : ∀ g w, φ (Algebra.TensorProduct.map (X.target.act g) (Y.source.act g) w) =
      planeAct g (φ w) := fun g w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [φ, hX, hf]
  have hgen : ∀ ξ, φ (X.target.comoment ξ ⊗ₜ 1 + 1 ⊗ₜ Y.source.comoment ξ) = planeComoment ξ :=
    fun ξ ↦ by simp [φ, hμ, hm]
  have hz : ∀ w : invariants X Y, ∃ c, π w = algebraMap ℂ _ c := fun w ↦ by
    refine ⟨eval 0 (φ w), ?_⟩
    obtain ⟨n, hn⟩ := sub_mem_radical_of_planeAct (p := φ w) fun g ↦ by
      rw [← hφ]
      exact congrArg φ (Algebra.mem_iInf.1 w.2 g)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
    rw [← sub_eq_zero, ← AlgHom.commutes π, ← map_sub, h.eq_zero_iff]
    refine ⟨n, ?_⟩
    have hw : (w.1 - algebraMap ℂ _ (eval 0 (φ w))) ^ n = φ.symm r *
        (X.target.comoment (tangent 1) ⊗ₜ 1 + 1 ⊗ₜ Y.source.comoment (tangent 1)) :=
      φ.injective (by
        rw [map_mul, φ.apply_symm_apply, hgen, planeComoment_apply, toForm_tangent, one_smul, hr,
          map_pow, map_sub, φ.commutes, MvPolynomial.algebraMap_eq])
    exact hw ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  refine ⟨?_, fun z ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    rw [← AlgHom.commutes π, h.eq_zero_iff] at hc
    obtain ⟨n, hn⟩ := hc
    let ψ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] ℂ := (aeval 0).comp φ.toAlgHom
    have hle : Ideal.span (Set.range fun ξ ↦ X.target.comoment ξ ⊗ₜ[ℂ] (1 : Y.carrier) +
        (1 : X.carrier) ⊗ₜ[ℂ] Y.source.comoment ξ) ≤ RingHom.ker ψ := Ideal.span_le.2 (by
      rintro _ ⟨ξ, rfl⟩
      exact (congrArg (aeval (0 : Fin 2 → ℂ)) (hgen ξ)).trans (by simp [planeComoment_apply]))
    have hc : ψ (algebraMap ℂ _ c ^ n) = 0 := hle hn
    rw [map_pow, ψ.commutes] at hc
    exact eq_zero_of_pow_eq_zero hc
  · obtain ⟨w, rfl⟩ := h.surjective z
    exact (hz w).imp fun _ ↦ Eq.symm

/-- Over the trivial group the composite is the product. -/
theorem nonempty_algEquiv_tensorProduct {X : Correspondence G trivialGroup}
    {Y : Correspondence trivialGroup K} {Z : Correspondence G K} (h : X.IsComposite Y Z) :
    Nonempty (X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier) := by
  obtain ⟨π, h⟩ := h
  have hS : invariants X Y = ⊤ := eq_top_iff.2 fun z _ ↦ Algebra.mem_iInf.2 fun g ↦ by
    have h₁ : X.target.act g = AlgHom.id ℂ _ := by
      rw [algHom_trivialGroup g (1 : WithConv trivialGroup.Point).ofConv]
      exact AlgHom.ext X.target.act_unitPoint
    have h₂ : Y.source.act g = AlgHom.id ℂ _ := by
      rw [algHom_trivialGroup g (1 : WithConv trivialGroup.Point).ofConv]
      exact AlgHom.ext Y.source.act_unitPoint
    rw [AlgHom.mem_equalizer, h₁, h₂, Algebra.TensorProduct.map_id]
  have hI : zeroLocusIdeal X Y = ⊥ := by
    have : IsReduced (X.carrier ⊗[ℂ] Y.carrier) := (X.prod Y).isSymplectic.isReduced
    rw [zeroLocusIdeal, eq_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero, nilradical]
    refine Ideal.radical_mono (Ideal.span_le.2 ?_)
    rintro _ ⟨η, rfl⟩
    simp [eq_zero_of_trivialGroup η]
  let e : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] invariants X Y :=
    Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ hS.symm)
  refine ⟨e.trans (AlgEquiv.ofBijective π ⟨(injective_iff_map_eq_zero π).2 fun z hz ↦ ?_,
    h.surjective⟩)⟩
  exact Subtype.ext (by simpa [hI] using (h.eq_zero_iff z).1 hz)

/-- Over a reductive group the composite is that of the Hamiltonian algebras through the reduced
zero locus. -/
theorem isReducedComposite_of_isComposite (hH : IsReductive ℂ H.functions) {X : Correspondence G H}
    {Y : Correspondence H K} {Z : Correspondence G K} (h : X.IsComposite Y Z) :
    HamiltonianAlgebra.IsReducedComposite X.toAlgebra Y.toAlgebra Z.toAlgebra :=
  h.elim fun _ h ↦ h.isReducedComposite hH

/-- Every composite of the Hamiltonian algebras is isomorphic to that of the correspondences. -/
theorem isomorphic_of_isReducedComposite (hH : IsReductive ℂ H.functions) {X : Correspondence G H}
    {Y : Correspondence H K} {Z : Correspondence G K} (h : X.IsComposite Y Z)
    {W : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ K)}
    (hW : HamiltonianAlgebra.IsReducedComposite X.toAlgebra Y.toAlgebra W) :
    Z.toAlgebra.Isomorphic W :=
  h.elim fun _ h ↦ h.isomorphic_of_isReducedComposite hH hW

/-! ### Cotangent bundles -/

/-- Every group has a cotangent bundle, unique up to isomorphism. -/
theorem exists_isCotangent_iff (G : ComplexAlgebraicGroup) :
    ∃ C : Correspondence G G, ∀ C' : Correspondence G G, C'.IsCotangent ↔ C.Isomorphic C' := by
  obtain ⟨C, hC⟩ := exists_isCotangent G
  refine ⟨C, fun C' ↦ ⟨hC.isomorphic, fun ⟨f, hf⟩ ↦ ?_⟩⟩
  obtain ⟨e, he⟩ := hC
  have hf' : ∀ x, (e.trans f).symm (f x) = e.symm x := fun x ↦ by simp
  refine ⟨e.trans f, ?_⟩
  constructor <;> intros <;> simp only [AlgEquiv.trans_apply, ← hf.bracket, ← hf.source_act,
    ← hf.target_act, ← hf.source_comoment, ← hf.target_comoment, ← hf.scaling_act, hf',
    he.bracket_base, he.bracket_fibre_base, he.bracket_fibre, he.source_base, he.source_fibre,
    he.target_base, he.target_fibre, he.source_comoment, he.target_comoment, he.scaling_base,
    he.scaling_fibre, map_zero, map_neg, map_smul]

/-- The torus has a cotangent bundle. -/
theorem exists_isCotangent_multiplicativeGroup :
    ∃ C : Correspondence multiplicativeGroup multiplicativeGroup, C.IsCotangent :=
  exists_isCotangent _

/-- A trivialisation of a correspondence is one of its Hamiltonian algebra for which the scaling
fixes the functions on the group. -/
theorem isTrivialization_iff {C : Correspondence G G} {e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier} :
    IsTrivialization C e ↔ C.toAlgebra.IsCotangentTrivialization e ∧
      ∀ t f, C.scaling.act t (e (ComplexAlgebraicGroup.baseFunction f)) =
        e (ComplexAlgebraicGroup.baseFunction f) := by
  constructor
  · intro h
    exact ⟨⟨h.bracket_base, h.bracket_fibre_base, h.bracket_fibre, h.source_base, h.source_fibre,
      h.target_base, h.target_fibre, h.source_comoment, h.target_comoment⟩, h.scaling_base⟩
  · rintro ⟨h, hs⟩
    refine ⟨h.bracket_base, h.bracket_fibre_base, h.bracket_fibre, h.act_left_base,
      h.act_left_fibre, h.act_right_base, h.act_right_fibre, h.comoment_left, h.comoment_right, hs,
      fun t η ↦ neg_injective ?_⟩
    have hm : C.target.comoment η = -e (ComplexAlgebraicGroup.fibreFunction η) := h.comoment_right η
    rw [← map_neg, ← smul_neg, ← hm, C.scale_target_comoment]

end MooreTachikawaSanity

end
