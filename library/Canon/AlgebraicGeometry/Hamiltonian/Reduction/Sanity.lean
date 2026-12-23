import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Associativity
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Composite
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeUnique
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBundle
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ReducedComposite
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitRight
import Canon.Lemmas.Hamiltonian.FiniteTranslation
import Canon.Lemmas.Hamiltonian.PlanePair
import Canon.Lemmas.Hamiltonian.Shear
import Canon.Lemmas.Hamiltonian.ShearedPlane
import Canon.Lemmas.Hamiltonian.Square
import Canon.Lemmas.FurtherNotions.Hamiltonian.Associativity
import Canon.Lemmas.FurtherNotions.Hamiltonian.MiddleGroups
import Canon.Lemmas.FurtherNotions.Hamiltonian.PlanesCone
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Canon.Lemmas.Hamiltonian.SlTwoPlane
import Canon.Lemmas.Hamiltonian.Level
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReducedComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Capping
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.PlaneScaling

/-!
# Tests for composition by Hamiltonian reduction

The reduction of the symplectic plane by the torus is a point, the composite of morphisms of the
unit is the tensor product, the composite through the reduced locus has no nilpotents, two planes
compose along the torus that moves both, the plane composes with the point along the additive
group, cotangent bundles are identities, and composition is associative and unique up to
isomorphism.  Through the reduced zero locus, cotangent bundles are identities of reduced
algebras, two planes compose, and the line with moment map `x²` composes to a reduced point.
-/

noncomputable section

namespace HamiltonianReductionSanity

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness HamiltonianAlgebra

/-- The ideal of the two axes of the plane. -/
def axes : Ideal (PoissonPlane.Plane ℂ) := Ideal.span {X 0 * X 1}

/-- The exponent of the product of the coordinates. -/
def diagonalExponent : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

/-- The product of the coordinates as a monomial. -/
theorem X_mul_X : (X 0 * X 1 : PoissonPlane.Plane ℂ) = monomial diagonalExponent 1 := by
  rw [X, X, monomial_mul, one_mul, diagonalExponent]

/-- Membership in the ideal of the axes, by monomials. -/
theorem mem_axes (p : PoissonPlane.Plane ℂ) :
    p ∈ axes ↔ ∀ m, m 0 = 0 ∨ m 1 = 0 → p.coeff m = 0 := by
  rw [axes, Ideal.mem_span_singleton', X_mul_X]
  have hle : ∀ m : Fin 2 →₀ ℕ, diagonalExponent ≤ m ↔ 1 ≤ m 0 ∧ 1 ≤ m 1 := by
    intro m
    constructor
    · exact fun h ↦ ⟨by simpa [diagonalExponent] using h 0, by simpa [diagonalExponent] using h 1⟩
    · intro h i
      fin_cases i <;> simp [diagonalExponent, h.1, h.2]
  constructor
  · rintro ⟨q, rfl⟩ m hm
    rw [coeff_mul_monomial', if_neg]
    rw [hle]
    omega
  · intro h
    refine ⟨∑ m ∈ p.support, monomial (m - diagonalExponent) (p.coeff m), ?_⟩
    rw [Finset.sum_mul]
    conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [monomial_mul, mul_one, tsub_add_cancel_of_le]
    rw [hle]
    by_contra hc
    exact MvPolynomial.mem_support_iff.1 hm (h m (by omega))

/-- The ideal of the axes is radical. -/
theorem axes_radical : axes.radical = axes := by
  refine le_antisymm ?_ Ideal.le_radical
  let r : Fin 2 → PoissonPlane.Plane ℂ →ₐ[ℂ] PoissonPlane.Plane ℂ := fun i ↦
    aeval fun j ↦ if j = i then X j else 0
  have hr : ∀ i (m : Fin 2 →₀ ℕ) (p : PoissonPlane.Plane ℂ), (∀ j, j ≠ i → m j = 0) →
      (r i p).coeff m = p.coeff m := by
    intro i m p hm
    induction p using MvPolynomial.induction_on' with
    | add u v hu hv => rw [map_add, coeff_add, hu, hv, coeff_add]
    | monomial n c =>
      by_cases hn : ∀ j, j ≠ i → n j = 0
      · congr 1
        rw [aeval_monomial, monomial_eq, ← algebraMap_eq]
        congr 1
        refine Finsupp.prod_congr fun j hj ↦ ?_
        rw [if_pos]
        by_contra hne
        exact Finsupp.mem_support_iff.1 hj (hn j hne)
      · obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ n j ≠ 0 := by
          by_contra hc
          exact hn fun j hji ↦ by_contra fun hj ↦ hc ⟨j, hji, hj⟩
        rw [aeval_monomial, coeff_monomial, if_neg (fun e : n = m ↦ hj (by rw [e]; exact hm j hji)),
          Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj)
            (by rw [if_neg hji, zero_pow hj]), mul_zero, coeff_zero]
  intro p hp
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hp
  refine (mem_axes p).2 fun m hm ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ j, j ≠ i → m j = 0 := by
    rcases hm with e | e
    · exact ⟨1, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨0, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have h0 : r i (X 0 * X 1) = 0 := by fin_cases i <;> simp [r]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hn
  have h1 : (r i p) ^ n = 0 := by rw [← map_pow, ← hq, map_mul, h0, mul_zero]
  rw [← hr i m p hi, eq_zero_of_pow_eq_zero h1, coeff_zero]

/-- A monomial is scaled by a point with its weight. -/
theorem coeff_planeAct (t : ℂˣ) (m : Fin 2 →₀ ℕ) (p : PoissonPlane.Plane ℂ) :
    (planeAct (point t) p).coeff m = p.coeff m * (((t : ℂ)⁻¹) ^ m 0 * (t : ℂ) ^ m 1) := by
  induction p using MvPolynomial.induction_on' with
  | add u v hu hv => rw [map_add, coeff_add, hu, hv, coeff_add]; ring
  | monomial n r =>
    have : planeAct (point t) (monomial n r) =
        monomial n (r * (((t : ℂ)⁻¹) ^ n 0 * (t : ℂ) ^ n 1)) := by
      rw [planeAct, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two,
        algebraMap_eq]
      simp [point_character, smul_eq_C_mul, mul_pow]
      simp only [← inv_pow, map_pow]
      ring
    rw [this, coeff_monomial, coeff_monomial]
    split_ifs with e
    · subst e; rfl
    · simp

/-- A function invariant modulo the axes is constant on them. -/
theorem sub_const_mem_axes (p : PoissonPlane.Plane ℂ)
    (h : ∀ g, planeAct g p - p ∈ axes) : p - C (constantCoeff p) ∈ axes := by
  refine (mem_axes _).2 fun m hm ↦ ?_
  by_cases hz : m = 0
  · subst hz; simp [constantCoeff_eq]
  rw [coeff_sub, coeff_C, if_neg (Ne.symm hz), sub_zero]
  by_contra hc
  have hk := (mem_axes _).1 (h (point (Units.mk0 (2 : ℂ) two_ne_zero))) m hm
  rw [coeff_sub, coeff_planeAct, Units.val_mk0, sub_eq_zero] at hk
  have h1 : ((2 : ℂ)⁻¹) ^ m 0 * (2 : ℂ) ^ m 1 = 1 := mul_left_cancel₀ hc (hk.trans (mul_one _).symm)
  have hpow : ∀ n : ℕ, (2 : ℂ) ^ n = 1 → n = 0 := fun n e ↦ by
    have : (2 : ℕ) ^ n = 1 := by exact_mod_cast e
    simpa using this
  rcases hm with e | e
  · rw [e, pow_zero, one_mul] at h1
    exact hz (Finsupp.ext fun k ↦ by fin_cases k <;> simp [e, hpow _ h1])
  · rw [e, pow_zero, mul_one, inv_pow, inv_eq_one] at h1
    exact hz (Finsupp.ext fun k ↦ by fin_cases k <;> simp [e, hpow _ h1])

/-- Brackets of functions vanishing on the axes vanish on them. -/
theorem bracket_mem_axes {a b : PoissonPlane.Plane ℂ} (ha : a ∈ axes) (hb : b ∈ axes) :
    planePoisson.bracket a b ∈ axes := by
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  rw [planePoisson.leibniz, PoissonPlane.bracket_mul_left _ u (X 0 * X 1) (X 0 * X 1),
    planePoisson.bracket_self, mul_zero, add_zero]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

/-- The plane times the point is the plane. -/
def toPlane : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ →ₐ[ℂ] PoissonPlane.Plane ℂ :=
  (Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)).toAlgHom

/-- The plane times the point is the plane, injectively. -/
theorem toPlane_injective : Function.Injective toPlane :=
  (Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)).injective

/-- The moment map at a tangent vector, on the plane times the point. -/
def moment (ξ : multiplicativeGroup.LieAlg) : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ :=
  planeComoment ξ ⊗ₜ[ℂ] (1 : ℂ) + (1 : PoissonPlane.Plane ℂ) ⊗ₜ[ℂ] levelComoment 0 ξ

/-- The moment map is a multiple of the product of the coordinates. -/
theorem toPlane_moment (ξ : multiplicativeGroup.LieAlg) :
    toPlane (moment ξ) = C (PointDerivation.toForm ℂ _ ξ (character 1)) * (X 0 * X 1) := by
  simp [moment, toPlane, levelComoment_apply, planeComoment_apply, smul_eq_C_mul]

/-- The zero fibre of the moment map of the plane is the union of the axes. -/
theorem momentIdeal_eq : momentIdeal planeOut (levelIn 0) = Ideal.comap toPlane axes := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun p hp ↦ ?_
  · rintro _ ⟨⟨u, ξ⟩, rfl⟩
    change toPlane (moment ξ) ∈ axes
    exact toPlane_moment ξ ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hp)
    have hprod : toPlane ((q ⊗ₜ[ℂ] (1 : ℂ)) * moment (tangent 1)) = toPlane p := by
      rw [map_mul, toPlane_moment, toForm_tangent, C_1, one_mul]
      exact (congrArg (· * _) (one_smul ℂ q)).trans hq
    exact toPlane_injective hprod ▸
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨(), tangent 1⟩, rfl⟩)

/-- The reduced zero fibre is the zero fibre. -/
theorem momentIdeal_radical :
    (momentIdeal planeOut (levelIn 0)).radical = momentIdeal planeOut (levelIn 0) := by
  exact (congrArg Ideal.radical momentIdeal_eq).trans
    ((Ideal.comap_radical toPlane axes).symm.trans
      ((congrArg (Ideal.comap toPlane) axes_radical).trans momentIdeal_eq.symm))

/-- The diagonal action on the plane times the point. -/
theorem toPlane_diagonalAct (g : multiplicativeGroup.Point) (p : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ) :
    toPlane (Algebra.TensorProduct.map (planeAction.act g) ((levelAction 0).act g) p) =
      planeAct g (toPlane p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u r =>
    rw [Algebra.TensorProduct.map_tmul, act_levelAction, HamiltonianAction.act_apply]
    simp [toPlane, planeAction, formAction_point]

/-- The reduction of the plane by the torus at zero is a point. -/
theorem isComposite_plane_point :
    IsComposite planeOut (levelIn 0) (closed (PoissonPlane.zeroBracket ℂ ℂ)) := by
  let o : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ →ₐ[ℂ] ℂ :=
    (aeval (fun _ : Fin 2 ↦ (0 : ℂ))).comp toPlane
  have ho : ∀ p, o p = constantCoeff (toPlane p) := fun p ↦ by
    simp [o]
  have hfix : ∀ g, planeAct g (X 0 * X 1) = (X 0 * X 1 : PoissonPlane.Plane ℂ) := fun g ↦ by
    have := planeAct_comoment g (tangent 1)
    rwa [planeComoment_apply, toForm_tangent, one_smul] at this
  have hI : ∀ q : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ,
      q ∈ momentIdeal planeOut (levelIn 0) ↔ toPlane q ∈ axes :=
    fun q ↦ iff_of_eq (congrArg (q ∈ ·) momentIdeal_eq)
  have hpres : ∀ (q : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ), toPlane q ∈ axes →
      q ∈ invariantsModulo planeOut (levelIn 0) (momentIdeal planeOut (levelIn 0)) := by
    intro q hq u g
    refine sub_mem ((hI _).2 ?_) ((hI q).2 hq)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hq
    refine (toPlane_diagonalAct g q).symm ▸ ?_
    rw [← hc, map_mul, hfix]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hinv : ∀ q : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ,
      q ∈ invariantsModulo planeOut (levelIn 0) (momentIdeal planeOut (levelIn 0)) →
        toPlane q - C (o q) ∈ axes := by
    intro q hq
    rw [ho]
    refine sub_const_mem_axes _ fun g ↦ ?_
    have h : toPlane (Algebra.TensorProduct.map (planeAction.act g) ((levelAction 0).act g) q - q) ∈
        axes := (hI _).1 (hq () g)
    rwa [map_sub, toPlane_diagonalAct] at h
  have hker : ∀ q : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ, toPlane q ∈ axes → o q = 0 := fun q hq ↦ by
    rw [ho, constantCoeff_eq]
    exact (mem_axes _).1 hq 0 (Or.inl rfl)
  refine ⟨o.comp (invariantsModulo planeOut (levelIn 0) _).val,
    fun (r : ℂ) ↦ ⟨⟨algebraMap ℂ (PoissonPlane.Plane ℂ ⊗[ℂ] ℂ) r,
      Subalgebra.algebraMap_mem _ r⟩, AlgHom.commutes o r⟩,
    fun z ↦ ⟨fun h0 ↦ (hI z.1).2 ?_, fun h ↦ hker z.1 ((hI z.1).1 h)⟩, fun z w ↦ ?_,
    fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  · have h := hinv z.1 z.2
    have h0' : o z.1 = 0 := h0
    rw [h0', C_0, sub_zero] at h
    exact h
  · have key : ∀ u v : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ,
        toPlane u - C (o u) ∈ axes → toPlane v - C (o v) ∈ axes →
          toPlane ((planePoisson.tensorProduct (PoissonPlane.zeroBracket ℂ ℂ)).bracket u v) ∈
            axes := by
      intro u v hu hv
      have e : toPlane ((planePoisson.tensorProduct (PoissonPlane.zeroBracket ℂ ℂ)).bracket u v) =
          planePoisson.bracket (toPlane u - C (o u)) (toPlane v - C (o v)) := by
        refine (rid_bracket planePoisson u v).trans ?_
        simp [toPlane, PoissonPlane.planeBracket_apply]
      exact e ▸ bracket_mem_axes hu hv
    have hr := key z.1 w.1 (hinv z.1 z.2) (hinv w.1 w.2)
    exact ⟨⟨_, hpres _ hr⟩, rfl, hker _ hr⟩

/-- The reduced composite of the plane with the point is a point too. -/
theorem isReducedComposite_plane_point :
    IsReducedComposite planeOut (levelIn 0) (closed (PoissonPlane.zeroBracket ℂ ℂ)) := by
  exact (isReducedComposite_iff_isComposite (Ideal.radical_eq_iff.1 momentIdeal_radical) _).2
    isComposite_plane_point

/-- Composing morphisms of the unit with the point changes nothing. -/
theorem isComposite_closed {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A) :
    IsComposite (closed P) (closed (PoissonPlane.zeroBracket ℂ ℂ)) (closed P) := by
  have hI : momentIdeal (closed P) (closed (PoissonPlane.zeroBracket ℂ ℂ)) = ⊥ := by
    refine le_antisymm (Ideal.span_le.2 ?_) bot_le
    rintro _ ⟨⟨k, _⟩, rfl⟩
    exact k.elim
  let e : A ⊗[ℂ] ℂ ≃ₐ[ℂ] A := Algebra.TensorProduct.rid ℂ ℂ A
  refine ⟨e.toAlgHom.comp (invariantsModulo (closed P) (closed _) _).val,
    fun x ↦ ⟨⟨e.symm x, fun k ↦ k.elim⟩, e.apply_symm_apply x⟩,
    fun z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun z w ↦ ⟨⟨_, fun k ↦ k.elim⟩, rfl, rid_bracket P z.1 w.1⟩,
    fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  · exact (congrArg (z.1 ∈ ·) hI).mpr
      (Ideal.mem_bot.2 (e.injective (h.trans (map_zero e).symm)))
  · have h0 : z.1 = 0 := Ideal.mem_bot.1 ((congrArg (z.1 ∈ ·) hI).mp h)
    exact (congrArg e h0).trans (map_zero e)

/-- Moment maps of level one on both sides have empty zero fibre. -/
theorem composite_levels :
    ∀ (G : ComplexAlgebraicGroup)
      (U : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun _ : Unit ↦ G))
      (V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun i : Empty ↦ i.elim))
      (W : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim))
      (ξ : G.LieAlg), (U.action (.inr ())).comoment ξ = 1 → (V.action (.inl ())).comoment ξ = 1 →
      IsComposite U V W → (1 : W.carrier) = 0 := by
  rintro G U V W ξ h₁ h₂ ⟨π, -, hker, -⟩
  have h : (1 : U.carrier ⊗[ℂ] V.carrier) + 1 ∈ momentIdeal U V := by
    refine Ideal.subset_span ⟨⟨(), ξ⟩, ?_⟩
    simp only [h₁, h₂]
    rfl
  have h1 : (1 : U.carrier ⊗[ℂ] V.carrier) ∈ momentIdeal U V := by
    have := Ideal.mul_mem_left (momentIdeal U V) (algebraMap ℂ _ (2 : ℂ)⁻¹) h
    rwa [one_add_one_eq_two, ← map_ofNat (algebraMap ℂ (U.carrier ⊗[ℂ] V.carrier)), ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one] at this
  exact (map_one π).symm.trans ((hker 1).2 h1)

/-- The point is not the composite of two points of level one. -/
theorem not_isComposite_levels :
    ¬ IsComposite (levelOut 1) (levelIn 1) (closed (PoissonPlane.zeroBracket ℂ ℂ)) := fun h ↦
  one_ne_zero (α := ℂ) <| composite_levels multiplicativeGroup (levelOut 1) (levelIn 1) _
    (tangent 1) ((levelComoment_apply 1 _).trans (by rw [toForm_tangent, mul_one]; rfl))
    ((levelComoment_apply 1 _).trans (by rw [toForm_tangent, mul_one]; rfl)) h

/-- The composite through the reduced zero locus has no nilpotent functions. -/
theorem reducedComposite_isReduced :
    ∀ (A B C : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim)),
      IsReducedComposite A B C → IsReduced C.carrier := by
  rintro A B C ⟨π, hπ, hker, -⟩
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hπ x
  rw [← map_pow, hker] at hn
  rw [hker]
  exact (Ideal.radical_idem (momentIdeal A B)).le ⟨n, hn⟩

/-- The composite keeps nilpotent functions, which the reduced composite does not. -/
theorem composite_dualNumber :
    IsComposite (closed (PoissonPlane.zeroBracket ℂ (DualNumber ℂ)))
        (closed (PoissonPlane.zeroBracket ℂ ℂ))
        (closed (PoissonPlane.zeroBracket ℂ (DualNumber ℂ))) ∧
      ¬ IsReducedComposite (closed (PoissonPlane.zeroBracket ℂ (DualNumber ℂ)))
        (closed (PoissonPlane.zeroBracket ℂ ℂ))
        (closed (PoissonPlane.zeroBracket ℂ (DualNumber ℂ))) := by
  refine ⟨isComposite_closed _, fun h ↦ ?_⟩
  have h1 : IsReduced (DualNumber ℂ) := reducedComposite_isReduced _ _ _ h
  have h2 : (DualNumber.eps : DualNumber ℂ) = 0 :=
    h1.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  simpa using congrArg TrivSqZeroExt.snd h2

/-- Composites of algebras with zero bracket have zero bracket. -/
theorem composite_bracket :
    ∀ (A B C : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim)),
      IsComposite A B C → (∀ u v, A.poisson.bracket u v = 0) →
        (∀ u v, B.poisson.bracket u v = 0) → ∀ u v, C.poisson.bracket u v = 0 := by
  rintro A B C ⟨π, hπ, hker, hbr, -⟩ hA hB u v
  obtain ⟨z, rfl⟩ := hπ u
  obtain ⟨w, rfl⟩ := hπ v
  obtain ⟨r, hr, hr'⟩ := hbr z w
  rw [← hr', hker]
  have h0 : ∀ p q : A.carrier ⊗[ℂ] B.carrier,
      (A.poisson.tensorProduct B.poisson).bracket p q = 0 := by
    intro p q
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp', add_zero]
    | tmul a b =>
      induction q using TensorProduct.induction_on with
      | zero => simp
      | add q q' hq hq' => simp only [map_add, hq, hq', add_zero]
      | tmul c d =>
        simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hA, hB]
  rw [hr, h0]
  exact Ideal.zero_mem _

/-- A composite of two points is no larger than a point. -/
theorem composite_scalars :
    ∀ (A B C : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim)),
      IsComposite A B C → Function.Surjective (algebraMap ℂ A.carrier) →
        Function.Surjective (algebraMap ℂ B.carrier) →
          Function.Surjective (algebraMap ℂ C.carrier) := by
  rintro A B C ⟨π, hπ, -⟩ hA hB x
  obtain ⟨z, rfl⟩ := hπ x
  have h : ∀ p : A.carrier ⊗[ℂ] B.carrier, ∃ r, algebraMap ℂ _ r = p := by
    intro p
    induction p using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add p q hp hq =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨r', hr'⟩ := hq
      exact ⟨r + r', by rw [map_add, hr, hr']⟩
    | tmul a b =>
      obtain ⟨r, rfl⟩ := hA a
      obtain ⟨r', rfl⟩ := hB b
      exact ⟨r * r', by simp [Algebra.algebraMap_eq_smul_one, smul_tmul', tmul_smul, smul_smul, mul_comm,
        Algebra.TensorProduct.one_def]⟩
  obtain ⟨r, hr⟩ := h z.1
  exact ⟨r, (AlgHom.commutes π r).symm.trans (congrArg π (Subtype.ext hr))⟩

/-- A residual comoment map that vanishes on the factor vanishes on the composite. -/
theorem composite_comoment :
    ∀ (G : ComplexAlgebraicGroup)
      (U : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun i : Empty ↦ i.elim))
      (B : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim))
      (W : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun i : Empty ↦ i.elim)),
      IsComposite U B W → (∀ ξ, (U.action (.inl ())).comoment ξ = 0) →
        ∀ ξ, (W.action (.inl ())).comoment ξ = 0 := by
  rintro G U B W ⟨π, -, hker, -, -, -, hc, -⟩ h ξ
  obtain ⟨r, hr, hr'⟩ := hc () ξ
  refine hr'.symm.trans ((hker r).2 ?_)
  rw [hr, h, zero_tmul]
  exact Ideal.zero_mem _

/-- The residual comoment map of the outgoing group is induced by that of the second factor. -/
theorem composite_comoment_right :
    ∀ (G : ComplexAlgebraicGroup)
      (A : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim))
      (V : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun _ : Unit ↦ G))
      (W : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun _ : Unit ↦ G)) (c : ℂ)
      (ξ : G.LieAlg), IsComposite A V W →
        (V.action (.inr ())).comoment ξ = algebraMap ℂ _ c →
          (W.action (.inr ())).comoment ξ = algebraMap ℂ _ c := by
  rintro G A V W c ξ ⟨π, -, -, -, -, -, -, hc⟩ h
  obtain ⟨r, hr, hr'⟩ := hc () ξ
  refine hr'.symm.trans ((congrArg π (Subtype.ext (hr.trans ?_))).trans (AlgHom.commutes π c))
  rw [h]
  exact (Algebra.TensorProduct.includeRight (R := ℂ) (A := A.carrier)).commutes c

/-- The residual action is the action on the factor. -/
theorem composite_action :
    ∀ (G : ComplexAlgebraicGroup)
      (U : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun i : Empty ↦ i.elim))
      (B : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim))
      (W : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun i : Empty ↦ i.elim)),
      IsComposite U B W → (∀ g u, (U.action (.inl ())).act g u = u) →
        ∀ g w, (W.action (.inl ())).act g w = w := by
  rintro G U B W ⟨π, hπ, -, -, ha, -⟩ h g w
  obtain ⟨z, rfl⟩ := hπ w
  obtain ⟨r, hr, hr'⟩ := ha () g z
  refine hr'.symm.trans (congrArg π (Subtype.ext (hr.trans ?_)))
  rw [show (U.action (.inl ())).act g = AlgHom.id ℂ U.carrier from AlgHom.ext (h g),
    Algebra.TensorProduct.map_id]
  rfl

section OutgoingAction

open ComplexAlgebraicGroup HamiltonianWitness

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- Non-example. Two points that the group of order two exchanges are no composite of the point
and two points that it fixes: the residual action of the outgoing group is part of the datum,
which for a finite group the comoment map does not see. -/
theorem not_isComposite_translation :
    ¬ IsComposite (closed (PoissonPlane.zeroBracket ℂ ℂ))
      (twoOut (trivialAction functionsBracket two)) (twoOut translation) := by
  rintro ⟨π, hπ, -, -, -, hr, -, -⟩
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let δ : two.functions := (Pi.single 1 1 : functionsTwo)
  obtain ⟨z, hz⟩ := hπ δ
  obtain ⟨r, h1, h2⟩ := hr () (constantPoint x) z
  have hfix : ∀ t : ℂ ⊗[ℂ] two.functions, Algebra.TensorProduct.map (AlgHom.id ℂ ℂ)
      ((trivialAction functionsBracket two).act (constantPoint x)) t = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add u v hu hv => rw [map_add, hu, hv]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, HamiltonianAction.act_apply]
      change a ⊗ₜ[ℂ] ((RightComodule.trivialAlgebra ℂ two.functions two.functions).formAction
        (constantPoint x).toLinearMap b) = a ⊗ₜ[ℂ] b
      rw [formAction_trivialAlgebra, AlgHom.toLinearMap_apply, map_one, one_smul]
  have h3 : π r = π z := congrArg π (Subtype.ext (h1.trans (hfix z.1)))
  rw [h2, hz] at h3
  have h4 : constantPoint x (rightShift (constantPoint x) δ) = constantPoint x δ :=
    congrArg (constantPoint x) h3
  rw [apply_rightShift, constantPoint_mul] at h4
  have h5 : (Pi.single 1 1 : functionsTwo) (x * x) = (Pi.single 1 1 : functionsTwo) x := h4
  rw [show x * x = 1 from by decide, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h5
  exact one_ne_zero h5

end OutgoingAction

/-- Two planes compose along the torus acting diagonally on both: the functions invariant on
the zero fibre, the cone `a b = -c²` spanned by `x ⊗ y`, `y ⊗ x` and the moment map, are closed
under the bracket. -/
theorem exists_isComposite_planes :
    ∃ W : HamiltonianAlgebra (Sum.elim oneTorus oneTorus), IsComposite planeFrom planeTo W := by
  have := smooth_multiplicativeGroup
  have h₁ : Algebra.FiniteType ℂ planeFrom.carrier :=
    inferInstanceAs (Algebra.FiniteType ℂ (PoissonPlane.Plane ℂ))
  have h₂ : Algebra.FiniteType ℂ planeTo.carrier :=
    inferInstanceAs (Algebra.FiniteType ℂ (PoissonPlane.Plane ℂ))
  obtain ⟨W, -, hW⟩ := exists_isComposite planeFrom planeTo (μ := torusIntegral)
    ⟨(torusIntegral_spec 1).1, fun f ↦ (torusIntegral_spec f).2⟩
  exact ⟨W, hW⟩

/-- A morphism out of the unit and one into the unit compose along every smooth group. -/
theorem exists_isComposite_unit {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    (X : HamiltonianAlgebra (Sum.elim noGroup fun _ : Unit ↦ G))
    (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) noGroup)) : ∃ Z, IsComposite X Y Z := by
  let x : HamiltonianAction X.poisson G := X.action (.inr ())
  let y : HamiltonianAction Y.poisson G := Y.action (.inl ())
  let d := x.tensor y
  obtain ⟨Q, hQ⟩ := d.exists_reducedBracket
  have hd : ∀ k g, diagonalAct X Y k g = d.act g := fun k g ↦ (x.tensor_act y g).symm
  have hI : momentIdeal X Y = d.zeroFibreIdeal :=
    congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)
  have hS : ∀ z, z ∈ invariantsModulo X Y (momentIdeal X Y) ↔
      Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra := fun z ↦ by
    rw [d.mk_mem_reducedAlgebra]
    refine ⟨fun h g ↦ ?_, fun h k g ↦ ?_⟩
    · rw [← hd () g, ← hI]; exact h () g
    · rw [hd, hI]; exact h g
  let π : invariantsModulo X Y (momentIdeal X Y) →ₐ[ℂ] d.reducedAlgebra :=
    ((Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal).comp (Subalgebra.val _)).codRestrict _
      fun z ↦ (hS z.1).mp z.2
  have key : ∀ (w : X.carrier ⊗[ℂ] Y.carrier) (x : d.reducedAlgebra),
      (x : _ ⧸ d.zeroFibreIdeal) = Ideal.Quotient.mk _ w →
        ∃ r : invariantsModulo X Y (momentIdeal X Y), r.1 = w ∧ π r = x := fun w x h ↦
    ⟨⟨w, (hS w).mpr (h ▸ x.2)⟩, rfl, Subtype.ext h.symm⟩
  refine ⟨closed Q, π, fun x ↦ ?_, fun z ↦ ?_, fun z w ↦ key _ _ (hQ _ _ _ _ rfl rfl),
    fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective x.1
    obtain ⟨r, -, hr⟩ := key z x hz.symm
    exact ⟨r, hr⟩
  · refine Iff.trans ?_ (SetLike.ext_iff.mp hI.symm z.1)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩

/-- The sheared plane composes with the point along the additive group, which is not reductive.
The functions `y` and `x y` are invariant on the zero fibre `y² = 0`, where their bracket does
not vanish; no function invariant on the plane restricts to `x y`. -/
theorem exists_isComposite_shear :
    ∃ Z, IsComposite (outgoing additiveAction)
      (incomingPoint additiveGroup) Z ∧ ∃ u v, Z.poisson.bracket u v ≠ 0 := by
  have := smooth_additiveGroup
  let S := outgoing additiveAction
  let P := incomingPoint additiveGroup
  obtain ⟨Z, hZ⟩ := exists_isComposite_unit S P
  refine ⟨Z, hZ, ?_⟩
  obtain ⟨π, -, hker, hbr, -⟩ := hZ
  let A := PoissonPlane.Plane ℂ
  let φ : A ⊗[ℂ] ℂ →ₐ[ℂ] DualNumber ℂ :=
    (aeval ![0, DualNumber.eps]).comp (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom
  have hφ : momentIdeal S P ≤ RingHom.ker φ.toRingHom := Ideal.span_le.2 <| by
    rintro _ ⟨⟨u, ξ⟩, rfl⟩
    change φ (additiveComoment ξ ⊗ₜ[ℂ] (1 : ℂ) + (1 : A) ⊗ₜ[ℂ] (0 : ℂ)) = 0
    simp [φ, A, additiveComoment_apply, pow_two]
  have hI : ∀ c : A, (c * X 1 ^ 2) ⊗ₜ[ℂ] (1 : ℂ) ∈ momentIdeal S P := fun c ↦ by
    obtain ⟨ξ, hξ⟩ := exists_tangent_coordinate
    have h : (c * X 1 ^ 2) ⊗ₜ[ℂ] (1 : ℂ) = ((2 : ℂ) • c) ⊗ₜ[ℂ] (1 : ℂ) *
        (additiveComoment ξ ⊗ₜ[ℂ] (1 : ℂ) + (1 : A) ⊗ₜ[ℂ] (0 : ℂ)) := by
      simp [additiveComoment_apply, hξ, A]
    exact Set.mem_of_eq_of_mem h (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨(), ξ⟩, rfl⟩))
  have hmem : ∀ p : A, (∀ g, ∃ c, shearAct g p - p = c * X 1 ^ 2) →
      p ⊗ₜ[ℂ] (1 : ℂ) ∈ invariantsModulo S P (momentIdeal S P) := by
    intro p hp u g
    obtain ⟨c, hc⟩ := hp g
    have h : shearAct g p ⊗ₜ[ℂ] (1 : ℂ) - p ⊗ₜ[ℂ] (1 : ℂ) =
        (c * X 1 ^ 2) ⊗ₜ[ℂ] (1 : ℂ) := by
      rw [← TensorProduct.sub_tmul, hc]
    refine Set.mem_of_eq_of_mem (Eq.trans (congrArg (fun q : A ⊗[ℂ] ℂ ↦ q - p ⊗ₜ[ℂ] (1 : ℂ)) ?_) h)
      (hI c)
    exact congrArg₂ (· ⊗ₜ[ℂ] ·)
      ((additiveAction.act_apply g p).trans (formAction_shear g p))
      (act_trivialAction (PoissonPlane.zeroBracket ℂ ℂ) additiveGroup g 1)
  have hy := hmem (X 1) fun g ↦ ⟨0, by simp [shearAct]⟩
  have hxy := hmem (X 0 * X 1) fun g ↦
    ⟨-C (g coordinate), by simp [shearAct]; ring⟩
  obtain ⟨r, hr, hr'⟩ := hbr ⟨_, hy⟩ ⟨_, hxy⟩
  refine ⟨π ⟨_, hy⟩, π ⟨_, hxy⟩, fun h0 ↦ ?_⟩
  have h : φ ((planePoisson.tensorProduct (PoissonPlane.zeroBracket ℂ ℂ)).bracket
      ((X 1 : A) ⊗ₜ[ℂ] (1 : ℂ)) ((X 0 * X 1 : A) ⊗ₜ[ℂ] (1 : ℂ))) = 0 :=
    (congrArg φ hr).symm.trans (hφ ((hker r).1 (hr'.trans h0)))
  have h1 : φ ((planePoisson.tensorProduct (PoissonPlane.zeroBracket ℂ ℂ)).bracket
      ((X 1 : A) ⊗ₜ[ℂ] (1 : ℂ)) ((X 0 * X 1 : A) ⊗ₜ[ℂ] (1 : ℂ))) = -DualNumber.eps :=
    (congrArg (aeval ![0, DualNumber.eps]) (rid_bracket planePoisson _ _)).trans <| by
      simp [PoissonPlane.planeBracket_apply, A]
  have h2 := congrArg TrivSqZeroExt.snd (h1.symm.trans h)
  simp at h2

/-- The cotangent bundle of the torus is the identity of composition on both sides. -/
theorem cotangent_torus_identity :
    ∃ T : HamiltonianAlgebra (Sum.elim oneTorus oneTorus), T.IsCotangent ∧
      IsComposite T planeFrom planeFrom ∧ IsComposite planeFrom T planeFrom := by
  have := smooth_multiplicativeGroup
  obtain ⟨T, hT, -⟩ := exists_isCotangent_of_smooth multiplicativeGroup
  exact ⟨T, hT, isComposite_cotangent_left T hT planeFrom,
    isComposite_cotangent_right planeFrom T hT⟩

/-- The cotangent bundle of a smooth group is a left and right identity. -/
theorem cotangent_identity {G H : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    [Algebra.Smooth ℂ H.functions]
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H))
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)}
    {T' : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) fun _ : Unit ↦ H)}
    (hT : T.IsCotangent) (hT' : T'.IsCotangent) : IsComposite T X X ∧ IsComposite X T' X :=
  ⟨isComposite_cotangent_left T hT X, isComposite_cotangent_right X T' hT'⟩

/-- A Hamiltonian algebra is isomorphic to itself. -/
theorem isomorphic_refl {ι : Type} {G : ι → ComplexAlgebraicGroup} (X : HamiltonianAlgebra G) :
    X.Isomorphic X :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition depends on the isomorphism classes alone and is associative along the tori. -/
theorem composite_unique_and_associative
    {X Y W U V P Q : HamiltonianAlgebra (Sum.elim oneTorus oneTorus)}
    (hU : IsComposite X Y U) (hV : IsComposite Y W V) (hP : IsComposite U W P)
    (hQ : IsComposite X V Q) :
    P.Isomorphic Q ∧ ∀ U', IsComposite X Y U' → U.Isomorphic U' := by
  have := smooth_multiplicativeGroup
  have hμ : RightComodule.IsNormalizedIntegral torusIntegral :=
    ⟨(torusIntegral_spec 1).1, fun f ↦ (torusIntegral_spec f).2⟩
  exact ⟨hU.isomorphic_assoc hV hP hQ hμ hμ, fun U' hU' ↦
    hU.isomorphic (isomorphic_refl X) (isomorphic_refl Y) hU'⟩

/-- When the scheme-theoretic zero fibre is reduced, the composite through the reduced zero locus is
the composite. -/
theorem reducedComposite_iff {a b c : Unit → ComplexAlgebraicGroup}
    (X : HamiltonianAlgebra (Sum.elim a b)) (Y : HamiltonianAlgebra (Sum.elim b c))
    (Z : HamiltonianAlgebra (Sum.elim a c)) (h : (momentIdeal X Y).IsRadical) :
    IsReducedComposite X Y Z ↔ IsComposite X Y Z :=
  isReducedComposite_iff_isComposite h Z

/-- The cotangent bundle of a smooth group is a left and right identity for composition of
reduced algebras through the reduced zero locus. -/
theorem cotangent_reduced_identity {G H : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    [Algebra.Smooth ℂ H.functions]
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)) [IsReduced X.carrier]
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)}
    {T' : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) fun _ : Unit ↦ H)}
    (hT : T.IsCotangent) (hT' : T'.IsCotangent) :
    IsReducedComposite T X X ∧ IsReducedComposite X T' X :=
  ⟨isReducedComposite_cotangent_left T hT X, isReducedComposite_cotangent_right X T' hT'⟩

/-- The cotangent bundle of the torus composes with the plane through the reduced zero locus to
the plane, and to nothing else. -/
theorem cotangent_torus_reduced_identity :
    ∃ T : HamiltonianAlgebra (Sum.elim oneTorus oneTorus), T.IsCotangent ∧
      IsReducedComposite T planeFrom planeFrom ∧ IsReducedComposite planeFrom T planeFrom ∧
        ∀ W, IsReducedComposite T planeFrom W → W.Isomorphic planeFrom := by
  have := smooth_multiplicativeGroup
  have : IsReduced planeFrom.carrier := inferInstanceAs (IsReduced (PoissonPlane.Plane ℂ))
  obtain ⟨T, hT, -⟩ := exists_isCotangent_of_smooth multiplicativeGroup
  refine ⟨T, hT, isReducedComposite_cotangent_left T hT planeFrom,
    isReducedComposite_cotangent_right planeFrom T hT, fun W hW ↦ ?_⟩
  exact hW.isomorphic (isomorphic_refl T) (isomorphic_refl planeFrom)
    (isReducedComposite_cotangent_left T hT planeFrom)

/-- The zero fibre of the moment map of two planes, the cone `a b + c d = 0`, is reduced. -/
theorem momentIdeal_planes_isRadical : (momentIdeal planeFrom planeTo).IsRadical := by
  let e := MvPolynomial.tensorEquivSum ℂ (Fin 2) (Fin 2) ℂ
  let q : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
    X (.inl 0) * X (.inl 1) + X (.inr 0) * X (.inr 1)
  have hq : Prime q := by
    let f : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := Sum.elim ![.inl 0, .inl 1] ![.inr 0, .inr 1] ∘
          Sum.elim ![.inl 0, .inr 0] ![.inl 1, .inr 1]
        invFun := Sum.elim ![.inl 0, .inl 1] ![.inr 0, .inr 1] ∘
          Sum.elim ![.inl 0, .inr 0] ![.inl 1, .inr 1]
        left_inv := by decide
        right_inv := by decide }
    let c : Fin 2 →₀ ℂ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
    have hc : ∀ i, c i = 1 := fun i ↦ rfl
    have h : Irreducible (sumSMulXSMulY c) := irreducible_sumSMulXSMulY c
      ⟨0, by simp [c], 1, by simp [c], by decide⟩ fun r hr ↦ isUnit_of_dvd_one (hc 0 ▸ hr 0)
    have he : MvPolynomial.renameEquiv ℂ f (sumSMulXSMulY c) = q := by
      simp [sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
        Fin.sum_univ_two, hc, f, q]
    rw [← he]
    exact (MulEquiv.prime_iff (MvPolynomial.renameEquiv ℂ f).toMulEquiv).2 h.prime
  have hgen : ∀ ξ, e (planeComoment ξ ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] planeComoment ξ) =
      PointDerivation.toForm ℂ _ ξ (character 1) • q := fun ξ ↦ by
    rw [planeComoment_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add,
      map_smul]
    congr 1
    rw [map_add, ← mul_one (1 : PoissonPlane.Plane ℂ), ← Algebra.TensorProduct.tmul_mul_tmul,
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul]
    simp [e, q]
  have hm : momentIdeal planeFrom planeTo = Ideal.comap e (Ideal.span {q}) := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun p hp ↦ ?_
    · rintro _ ⟨⟨u, ξ⟩, rfl⟩
      refine Ideal.mem_comap.2 (Set.mem_of_eq_of_mem (hgen ξ) ?_)
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self q)
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hp)
      let m : MvPolynomial (Fin 2) ℂ ⊗[ℂ] MvPolynomial (Fin 2) ℂ :=
        planeComoment (tangent 1) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] planeComoment (tangent 1)
      have h : p = e.symm r * m := e.injective <| by
        rw [map_mul, AlgEquiv.apply_symm_apply, hgen, toForm_tangent, one_smul, mul_comm]
        exact hr
      rw [h]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨(), tangent 1⟩, rfl⟩)
  rw [hm]
  exact ((Ideal.span_singleton_prime hq.ne_zero).2 hq).isRadical.comap _

/-- Two planes compose along the torus acting diagonally through the reduced zero locus. -/
theorem exists_isReducedComposite_planes :
    ∃ W : HamiltonianAlgebra (Sum.elim oneTorus oneTorus),
      IsReducedComposite planeFrom planeTo W :=
  exists_isComposite_planes.imp fun W hW ↦
    (isReducedComposite_iff_isComposite momentIdeal_planes_isRadical W).2 hW

/-- The composite of two planes along the torus is the cone `a b + c ^ 2 = 0` with the brackets
`{a, b} = -2 c`, `{c, a} = -a` and `{c, b} = b`. -/
theorem isReducedComposite_planes_cone :
    ∃ W : HamiltonianAlgebra (Sum.elim oneTorus oneTorus), IsReducedComposite planeFrom planeTo W ∧
      ∃ a b c : W.carrier,
        Function.Surjective (aeval ![a, b, c] : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] W.carrier) ∧
        RingHom.ker (aeval ![a, b, c] : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] W.carrier) =
          Ideal.span {X 0 * X 1 + X 2 ^ 2} ∧
        W.poisson.bracket a b = -2 * c ∧ W.poisson.bracket c a = -a ∧
          W.poisson.bracket c b = b := by
  obtain ⟨W, hW⟩ := exists_isReducedComposite_planes
  obtain ⟨p, h⟩ := FurtherNotions.Hamiltonian.exists_cone hW
  have hp : ![p 0, p 1, p 2] = p := funext fun i ↦ by fin_cases i <;> rfl
  exact ⟨W, hW, p 0, p 1, p 2, hp ▸ h.1, hp ▸ h.2.1, h.2.2⟩

/-- Moment maps of level one on both sides have empty reduced zero locus. -/
theorem reducedComposite_levels :
    ∀ (G : ComplexAlgebraicGroup)
      (U : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun _ : Unit ↦ G))
      (V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun i : Empty ↦ i.elim))
      (W : HamiltonianAlgebra (Sum.elim (fun i : Empty ↦ i.elim) fun i : Empty ↦ i.elim))
      (ξ : G.LieAlg), (U.action (.inr ())).comoment ξ = 1 → (V.action (.inl ())).comoment ξ = 1 →
      IsReducedComposite U V W → (1 : W.carrier) = 0 := by
  rintro G U V W ξ h₁ h₂ ⟨π, -, hker, -⟩
  have h : (1 : U.carrier ⊗[ℂ] V.carrier) + 1 ∈ momentIdeal U V := by
    refine Ideal.subset_span ⟨⟨(), ξ⟩, ?_⟩
    simp only [h₁, h₂]
    rfl
  have h1 : (1 : U.carrier ⊗[ℂ] V.carrier) ∈ momentIdeal U V := by
    have := Ideal.mul_mem_left (momentIdeal U V) (algebraMap ℂ _ (2 : ℂ)⁻¹) h
    rwa [one_add_one_eq_two, ← map_ofNat (algebraMap ℂ (U.carrier ⊗[ℂ] V.carrier)), ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one] at this
  exact (map_one π).symm.trans ((hker 1).2 (Ideal.le_radical h1))

/-- The zero fibre of the square is the doubled origin. -/
theorem momentIdeal_square :
    momentIdeal squareOut (levelIn 0) = Ideal.comap (Algebra.TensorProduct.rid ℂ ℂ (Polynomial ℂ))
      (Ideal.span {Polynomial.X ^ 2}) := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun p hp ↦ ?_
  · rintro _ ⟨⟨u, ξ⟩, rfl⟩
    change Algebra.TensorProduct.rid ℂ ℂ (Polynomial ℂ)
      ((levelComoment 1 ξ • Polynomial.X ^ 2) ⊗ₜ[ℂ] (1 : ℂ) +
        (1 : Polynomial ℂ) ⊗ₜ[ℂ] levelComoment 0 ξ) ∈ Ideal.span {Polynomial.X ^ 2}
    simpa [levelComoment_apply, Polynomial.smul_eq_C_mul] using
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hp)
    let m : Polynomial ℂ ⊗[ℂ] ℂ := (levelComoment 1 (tangent 1) • Polynomial.X ^ 2) ⊗ₜ[ℂ]
      (1 : ℂ) + (1 : Polynomial ℂ) ⊗ₜ[ℂ] levelComoment 0 (tangent 1)
    have hm : Algebra.TensorProduct.rid ℂ ℂ (Polynomial ℂ) ((r ⊗ₜ[ℂ] (1 : ℂ)) * m) =
        r * Polynomial.X ^ 2 := by
      simp [m, levelComoment_apply, toForm_tangent]
    have h : p = (r ⊗ₜ[ℂ] (1 : ℂ)) * m :=
      (Algebra.TensorProduct.rid ℂ ℂ (Polynomial ℂ)).injective (hr.symm.trans hm.symm)
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨(), tangent 1⟩, rfl⟩)

/-- Every function is fixed on the square times the point. -/
theorem mem_invariants_square (I : Ideal (Polynomial ℂ ⊗[ℂ] ℂ)) (z : Polynomial ℂ ⊗[ℂ] ℂ) :
    z ∈ invariantsModulo squareOut (levelIn 0) I := by
  intro u g
  have h : diagonalAct squareOut (levelIn 0) u g z = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
    | tmul x y =>
      exact congrArg₂ (· ⊗ₜ[ℂ] ·)
        (act_trivialAction (PoissonPlane.zeroBracket ℂ (Polynomial ℂ)) _ g x)
        (act_levelAction 0 g y)
  exact (sub_eq_zero.2 h).symm ▸ I.zero_mem

/-- The reduced composite of the square with the point is the point: the reduced zero locus of
`x ↦ x²` is the origin. -/
theorem isReducedComposite_square_point :
    IsReducedComposite squareOut (levelIn 0) (closed (PoissonPlane.zeroBracket ℂ ℂ)) := by
  let e : Polynomial ℂ ⊗[ℂ] ℂ ≃ₐ[ℂ] Polynomial ℂ := Algebra.TensorProduct.rid ℂ ℂ _
  have hI : ∀ z : Polynomial ℂ ⊗[ℂ] ℂ,
      z ∈ (momentIdeal squareOut (levelIn 0)).radical ↔ (e z).eval 0 = 0 := fun z ↦ by
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨2, ?_⟩⟩
    · have hn' : e (z ^ n) ∈ Ideal.span {Polynomial.X ^ 2} :=
        (iff_of_eq (congrArg (z ^ n ∈ ·) momentIdeal_square)).1 hn
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn'
      refine eq_zero_of_pow_eq_zero (n := n) ?_
      rw [← Polynomial.eval_pow, ← map_pow, ← hr]
      simp
    · refine (iff_of_eq (congrArg (z ^ 2 ∈ ·) momentIdeal_square)).2 ?_
      change e (z ^ 2) ∈ Ideal.span {Polynomial.X ^ 2}
      rw [Ideal.mem_span_singleton, map_pow]
      exact pow_dvd_pow_of_dvd
        (Polynomial.X_dvd_iff.2 (by rwa [Polynomial.coeff_zero_eq_eval_zero])) 2
  refine ⟨((Polynomial.aeval (0 : ℂ)).comp e.toAlgHom).comp
      (invariantsModulo squareOut (levelIn 0) _).val,
    fun (r : ℂ) ↦ ⟨⟨algebraMap ℂ (Polynomial ℂ ⊗[ℂ] ℂ) r, Subalgebra.algebraMap_mem _ r⟩,
      AlgHom.commutes ((Polynomial.aeval (0 : ℂ)).comp e.toAlgHom) r⟩, fun z ↦ ?_,
    ⟨fun z ↦ ⟨z, mem_invariants_square _ _, rfl⟩, fun z w _ _ ↦ ?_⟩,
    fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  · exact (hI z.1).symm
  · refine ⟨⟨_, mem_invariants_square _ _⟩, rfl, ?_⟩
    change Polynomial.aeval (0 : ℂ) (e _) = _
    refine (congrArg (Polynomial.aeval (0 : ℂ))
      (rid_bracket (PoissonPlane.zeroBracket ℂ (Polynomial ℂ)) z.1 w.1)).trans ?_
    simp [PoissonPlane.zeroBracket_apply]
    rfl

/-- The point is not the composite of the square with the point, which is a doubled point. -/
theorem not_isComposite_square_point :
    ¬ IsComposite squareOut (levelIn 0) (closed (PoissonPlane.zeroBracket ℂ ℂ)) := by
  rintro ⟨π, -, hker, -⟩
  let x : invariantsModulo squareOut (levelIn 0) (momentIdeal squareOut (levelIn 0)) :=
    ⟨(Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : ℂ), mem_invariants_square _ _⟩
  have h2 : π (x ^ 2) = 0 := (hker _).2 <| by
    refine (iff_of_eq (congrArg
      (((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ^ 2 ∈ ·) momentIdeal_square)).2 ?_
    change Algebra.TensorProduct.rid ℂ ℂ (Polynomial ℂ) (((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ]
      (1 : ℂ)) ^ 2) ∈ Ideal.span {Polynomial.X ^ 2}
    simp
  rw [map_pow] at h2
  have h1 : π x = 0 := eq_zero_of_pow_eq_zero (R := ℂ) h2
  have h := (iff_of_eq (congrArg (((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ∈ ·)
    momentIdeal_square)).1 ((hker x).1 h1)
  change Algebra.TensorProduct.rid ℂ ℂ (Polynomial ℂ)
    ((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ∈ Ideal.span {Polynomial.X ^ 2} at h
  rw [Algebra.TensorProduct.rid_tmul, one_smul, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff] at h
  simpa using h 1 one_lt_two

/-! ### Reduced zero loci -/

section Point

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A} {G : ComplexAlgebraicGroup}

/-- The moment map on the product with a point is that of the first factor. -/
theorem mem_momentIdeal_point (a : HamiltonianAction P G) (z : A ⊗[ℂ] ℂ) :
    z ∈ momentIdeal (outgoing a) (incomingPoint G) ↔
      Algebra.TensorProduct.rid ℂ ℂ A z ∈ Ideal.span (Set.range a.comoment) := by
  constructor
  · have hle : momentIdeal (outgoing a) (incomingPoint G) ≤ Ideal.comap
        (Algebra.TensorProduct.rid ℂ ℂ A) (Ideal.span (Set.range a.comoment)) :=
      Ideal.span_le.2 <| by
        rintro _ ⟨⟨_, ξ⟩, rfl⟩
        refine Ideal.subset_span ⟨ξ, ?_⟩
        change _ = Algebra.TensorProduct.rid ℂ ℂ A
          (a.comoment ξ ⊗ₜ[ℂ] (1 : ℂ) + (1 : A) ⊗ₜ[ℂ] (0 : ℂ))
        simp
    exact fun hz ↦ hle hz
  · intro hz
    let f : A →ₐ[ℂ] A ⊗[ℂ] ℂ := Algebra.TensorProduct.includeLeft
    have hle : Ideal.span (Set.range a.comoment) ≤
        Ideal.comap f (momentIdeal (outgoing a) (incomingPoint G)) := Ideal.span_le.2 <| by
      rintro _ ⟨ξ, rfl⟩
      refine Ideal.subset_span ⟨⟨(), ξ⟩, ?_⟩
      change a.comoment ξ ⊗ₜ[ℂ] (1 : ℂ) + (1 : A) ⊗ₜ[ℂ] (0 : ℂ) = _
      rw [tmul_zero, add_zero]
      rfl
    have h : f (Algebra.TensorProduct.rid ℂ ℂ A z) = z :=
      (Algebra.TensorProduct.rid ℂ ℂ A).symm_apply_apply z
    exact h ▸ hle hz

/-- The diagonal action on the product with a point is that on the first factor. -/
theorem rid_diagonalAct_point (a : HamiltonianAction P G) (k : Unit) (g : G.Point) (z : A ⊗[ℂ] ℂ) :
    Algebra.TensorProduct.rid ℂ ℂ A (diagonalAct (outgoing a) (incomingPoint G) k g z) =
      a.act g (Algebra.TensorProduct.rid ℂ ℂ A z) := by
  change Algebra.TensorProduct.rid ℂ ℂ A (Algebra.TensorProduct.map (a.act g)
    ((trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G).act g) z) = _
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c =>
    rw [Algebra.TensorProduct.map_tmul, HamiltonianAction.act_apply (trivialAction _ G)]
    simp [trivialAction, formAction_trivialAlgebra]

/-- The reduced zero locus on the product with a point is that on the first factor. -/
theorem mem_radical_point (a : HamiltonianAction P G) (z : A ⊗[ℂ] ℂ) :
    z ∈ (momentIdeal (outgoing a) (incomingPoint G)).radical ↔
      Algebra.TensorProduct.rid ℂ ℂ A z ∈ (Ideal.span (Set.range a.comoment)).radical :=
  exists_congr fun n ↦ (mem_momentIdeal_point a (z ^ n)).trans
    (iff_of_eq (congrArg (· ∈ Ideal.span (Set.range a.comoment)) (map_pow _ z n)))

/-- A function invariant modulo the moment ideal, on the first factor. -/
theorem act_sub_mem_point (a : HamiltonianAction P G) {z : A ⊗[ℂ] ℂ}
    (hz : z ∈ invariantsModulo (outgoing a) (incomingPoint G)
      (momentIdeal (outgoing a) (incomingPoint G))) (g : G.Point) :
    a.act g (Algebra.TensorProduct.rid ℂ ℂ A z) - Algebra.TensorProduct.rid ℂ ℂ A z ∈
      Ideal.span (Set.range a.comoment) :=
  (congrArg (· ∈ Ideal.span (Set.range a.comoment)) ((map_sub (Algebra.TensorProduct.rid ℂ ℂ A)
    _ z).trans (congrArg (· - _) (rid_diagonalAct_point a () g z)))).mp
      ((mem_momentIdeal_point a _).1 (hz () g))

end Point

section SlTwo

open FurtherTheorems.MooreTachikawa

/-- The plane with its action of `SL₂` composes with the point to the point: the moment map, which
takes all quadratic forms as values, vanishes at the origin alone. -/
theorem isReducedComposite_slPlane_point :
    IsReducedComposite (outgoing slPlaneAction) (incomingPoint (.specialLinear 2))
      (closed (PoissonPlane.zeroBracket ℂ ℂ)) := by
  let e := Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)
  let o : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ →ₐ[ℂ] ℂ := (aeval fun _ ↦ (0 : ℂ)).comp e.toAlgHom
  have ho : ∀ z, o z = constantCoeff (e z) := fun z ↦ by simp [o]
  have hrad : ∀ z : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ,
      z ∈ (momentIdeal (outgoing slPlaneAction) (incomingPoint (.specialLinear 2))).radical ↔
        o z = 0 := fun z ↦ (mem_radical_point slPlaneAction z).trans <| by
    rw [ho]
    exact mem_radical_span_slPlaneComoment (e z)
  have hinv : ∀ z : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ,
      z ∈ invariantsModulo (outgoing slPlaneAction) (incomingPoint (.specialLinear 2))
        (momentIdeal (outgoing slPlaneAction) (incomingPoint (.specialLinear 2))).radical :=
    fun z k g ↦ (hrad _).2 <| (map_sub o _ _).trans <| sub_eq_zero.2 <| (ho _).trans <|
      (congrArg constantCoeff ((rid_diagonalAct_point slPlaneAction k g z).trans
        (DFunLike.congr_fun (slPlaneAction_act g) _))).trans <|
          (constantCoeff_slPlaneAct g _).trans (ho z).symm
  refine ⟨o.comp (invariantsModulo _ _ _).val,
    fun (r : ℂ) ↦ ⟨⟨algebraMap ℂ (PoissonPlane.Plane ℂ ⊗[ℂ] ℂ) r, Subalgebra.algebraMap_mem _ r⟩,
      AlgHom.commutes o r⟩, fun z ↦ (hrad z.1).symm,
    ⟨fun z ↦ ⟨⟨algebraMap ℂ (PoissonPlane.Plane ℂ ⊗[ℂ] ℂ) (o z.1), Subalgebra.algebraMap_mem _ _⟩,
      Subalgebra.algebraMap_mem _ _, AlgHom.commutes o _⟩, fun z w hz hw ↦ ⟨⟨_, hinv _⟩, rfl, ?_⟩⟩,
    fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  have hlin : ∀ i, constantCoeff (pderiv i (e z.1)) = 0 :=
    constantCoeff_pderiv_of_invariant fun g ↦
      (DFunLike.congr_fun (slPlaneAction_act g) (e z.1)) ▸ act_sub_mem_point slPlaneAction hz g
  refine (ho _).trans ((congrArg constantCoeff (rid_bracket planePoisson z.1 w.1)).trans ?_)
  change constantCoeff (planePoisson.bracket (e z.1) (e w.1)) = 0
  simp [PoissonPlane.planeBracket_apply, hlin]

end SlTwo

/-- Non-example for a group that is not reductive.  The additive group shears the plane with moment
map `y² / 2`.  It fixes the function `x` on the zero locus `y = 0`, but no extension of `x` to the
doubled line `y² = 0`: the zero locus has no bracket, and the composite with the point does not
exist. -/
theorem not_exists_isReducedComposite_shear : ¬ ∃ Z : HamiltonianAlgebra (Sum.elim noGroup noGroup),
    IsReducedComposite (outgoing additiveAction) (incomingPoint additiveGroup) Z := by
  rintro ⟨Z, π, -, hker, ⟨hlift, -⟩, -⟩
  let e := Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)
  have hrad : ∀ z : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ,
      z ∈ (momentIdeal (outgoing additiveAction) (incomingPoint additiveGroup)).radical ↔
        restrictLine (e z) = 0 := fun z ↦
    (mem_radical_point additiveAction z).trans (mem_radical_span_additiveComoment (e z))
  let x : PoissonPlane.Plane ℂ ⊗[ℂ] ℂ := (X 0 : PoissonPlane.Plane ℂ) ⊗ₜ[ℂ] (1 : ℂ)
  have hx : x ∈ invariantsModulo (outgoing additiveAction) (incomingPoint additiveGroup)
      (momentIdeal (outgoing additiveAction) (incomingPoint additiveGroup)).radical := fun k g ↦ by
    refine (hrad _).2 ((congrArg restrictLine (map_sub e _ _)).trans ((map_sub _ _ _).trans
      (sub_eq_zero.2 ((congrArg restrictLine (rid_diagonalAct_point additiveAction k g x)).trans
        (restrictLine_act g _)))))
  obtain ⟨w, hw, hwx⟩ := hlift ⟨x, hx⟩
  have h1 : restrictLine (e w.1) = Polynomial.X := by
    have h := (hrad _).1 ((hker (w - ⟨x, hx⟩)).1 ((map_sub π _ _).trans (sub_eq_zero.2 hwx)))
    refine (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      ((congrArg restrictLine (map_sub e w.1 x)).symm.trans h))).trans ?_
    exact (congrArg restrictLine (one_smul ℂ (X 0 : PoissonPlane.Plane ℂ))).trans restrictLine_X.1
  have h2 : Polynomial.derivative (restrictLine (e w.1)) = 0 :=
    derivative_restrictLine (act_sub_mem_point additiveAction hw)
  rw [h1] at h2
  simp at h2

/-- Along no group, a reduced Hamiltonian algebra composes with the point to itself: the bracket,
the actions and the comoment maps stay the same. -/
theorem isReducedComposite_closed {ι : Type} {a : ι → ComplexAlgebraicGroup}
    (X : HamiltonianAlgebra (Sum.elim a noGroup)) [IsReduced X.carrier] :
    IsReducedComposite X (closed (PoissonPlane.zeroBracket ℂ ℂ)) X := by
  let e : X.carrier ⊗[ℂ] ℂ ≃ₐ[ℂ] X.carrier := Algebra.TensorProduct.rid ℂ ℂ _
  refine ⟨e.toAlgHom.comp (invariantsModulo _ _ _).val,
    fun x ↦ ⟨⟨e.symm x, fun k ↦ k.elim⟩, e.apply_symm_apply x⟩, fun z ↦ ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩,
    ⟨fun z ↦ ⟨z, fun k ↦ k.elim, rfl⟩,
      fun z w _ _ ↦ ⟨⟨_, fun k ↦ k.elim⟩, rfl, rid_bracket X.poisson z.1 w.1⟩⟩,
    fun i g z ↦ ⟨⟨_, fun k ↦ k.elim⟩, rfl, ?_⟩, fun i ↦ i.elim,
    fun i ξ ↦ ⟨⟨_, fun k ↦ k.elim⟩, rfl, one_smul ℂ _⟩, fun i ↦ i.elim⟩
  · exact (e.injective (h.trans (map_zero e).symm) : z.1 = 0) ▸ Ideal.zero_mem _
  · have h0 : z.1 ^ n = 0 := Ideal.mem_bot.1 (Ideal.span_le.2 (by
      rintro _ ⟨⟨k, _⟩, rfl⟩
      exact k.elim) hn)
    exact eq_zero_of_pow_eq_zero ((map_pow e z.1 n).symm.trans ((congrArg e h0).trans (map_zero e)))
  · exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x c ↦ by
      simp [e] : e.toAlgHom.comp (Algebra.TensorProduct.map ((X.action (.inl i)).act g)
        (AlgHom.id ℂ ℂ)) = ((X.action (.inl i)).act g).comp e.toAlgHom) z.1

section Families

open RightComodule FurtherNotions.Hamiltonian

variable {ι κ μ : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : μ → ComplexAlgebraicGroup}

/-- Composites through the reduced zero locus are unique up to isomorphism, for every group. -/
theorem reducedComposite_unique (X : HamiltonianAlgebra (Sum.elim a b))
    (Y : HamiltonianAlgebra (Sum.elim b c)) (Z Z' : HamiltonianAlgebra (Sum.elim a c))
    (h : IsReducedComposite X Y Z) (h' : IsReducedComposite X Y Z') : Z.Isomorphic Z' :=
  h.isomorphic (GarsideBaxter.MooreTachikawa.isomorphic_refl X)
    (GarsideBaxter.MooreTachikawa.isomorphic_refl Y) h'

/-- Whatever is isomorphic to a composite through the reduced zero locus is one. -/
theorem reducedComposite_congr {X : HamiltonianAlgebra (Sum.elim a b)}
    {Y : HamiltonianAlgebra (Sum.elim b c)} {Z W : HamiltonianAlgebra (Sum.elim a c)}
    (h : IsReducedComposite X Y Z) (hW : Z.Isomorphic W) : IsReducedComposite X Y W := by
  obtain ⟨e, hbr, hact, hmom⟩ := isomorphic_iff.1 hW
  obtain ⟨π, h⟩ := isReducedComposite_iff.1 h
  refine isReducedComposite_iff.2 ⟨e.toAlgHom.comp π, fun x ↦ ?_, fun z ↦ ?_, fun z w hz hw ↦ ?_,
    fun s g z ↦ ?_, fun s ξ ↦ ?_⟩
  · obtain ⟨z, hz, hzx⟩ := h.exists_mem (e.symm x)
    exact ⟨z, hz, (congrArg e hzx).trans (e.apply_symm_apply x)⟩
  · exact (map_eq_zero_iff e e.injective).trans (h.eq_zero_iff z)
  · obtain ⟨r, h₁, h₂⟩ := h.bracket z w hz hw
    exact ⟨r, h₁, (congrArg e h₂).trans (hbr _ _)⟩
  · obtain ⟨r, h₁, h₂⟩ := h.act s g z
    exact ⟨r, h₁, (congrArg e h₂).trans (hact _ _ _)⟩
  · obtain ⟨r, h₁, h₂⟩ := h.comoment s ξ
    exact ⟨r, h₁, (congrArg e h₂).trans (hmom _ _)⟩

variable [Finite κ] [∀ k, Algebra.Smooth ℂ (b k).functions] {φ : ∀ k, (b k).functions →ₗ[ℂ] ℂ}

/-- When the middle groups have normalised integrals, as reductive groups do, any two Hamiltonian
algebras have a composite through the reduced zero locus, and the composites form one isomorphism
class. -/
theorem exists_reducedComposite [∀ i, Algebra.Smooth ℂ (a i).functions]
    [∀ m, Algebra.Smooth ℂ (c m).functions] (hφ : ∀ k, IsNormalizedIntegral (φ k))
    (X : HamiltonianAlgebra (Sum.elim a b)) (Y : HamiltonianAlgebra (Sum.elim b c)) :
    ∃ Z : HamiltonianAlgebra (Sum.elim a c), ∀ W, IsReducedComposite X Y W ↔ Z.Isomorphic W := by
  obtain ⟨Z, hZ⟩ := exists_isReducedComposite hφ X Y
  exact ⟨Z, fun W ↦ ⟨reducedComposite_unique X Y Z W hZ, reducedComposite_congr hZ⟩⟩

/-- For such middle groups the functions on the composite are the functions on the product that the
middle groups fix, restricted to the zero locus of their moment map, with the bracket of the
product. -/
theorem reducedComposite_fixed (hφ : ∀ k, IsNormalizedIntegral (φ k))
    {X : HamiltonianAlgebra (Sum.elim a b)} {Y : HamiltonianAlgebra (Sum.elim b c)}
    {Z : HamiltonianAlgebra (Sum.elim a c)} (h : IsReducedComposite X Y Z)
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z) :
    ∃ π : S →ₐ[ℂ] Z.carrier, Function.Surjective π ∧
      (∀ z, π z = 0 ↔ z.1 ∈ (momentIdeal X Y).radical) ∧
      ∀ z w, ∃ r : S, r.1 = (X.poisson.tensorProduct Y.poisson).bracket z.1 w.1 ∧
        π r = Z.poisson.bracket (π z) (π w) := by
  obtain ⟨π, h⟩ := (isReducedComposite_iff_fixed hφ hS).1 h
  exact ⟨π, h.surjective, h.eq_zero_iff, fun z w ↦ h.bracket z w z.2 w.2⟩

/-- Composition through the reduced zero locus is associative along such middle groups. -/
theorem reducedComposite_assoc {ν : Type} {d : ν → ComplexAlgebraicGroup} [Finite μ]
    [∀ m, Algebra.Smooth ℂ (c m).functions] {ψ : ∀ m, (c m).functions →ₗ[ℂ] ℂ}
    (hφ : ∀ k, IsNormalizedIntegral (φ k)) (hψ : ∀ m, IsNormalizedIntegral (ψ m))
    {X : HamiltonianAlgebra (Sum.elim a b)} {Y : HamiltonianAlgebra (Sum.elim b c)}
    {W : HamiltonianAlgebra (Sum.elim c d)} {U : HamiltonianAlgebra (Sum.elim a c)}
    {V : HamiltonianAlgebra (Sum.elim b d)} {P Q : HamiltonianAlgebra (Sum.elim a d)}
    (hU : IsReducedComposite X Y U) (hP : IsReducedComposite U W P)
    (hV : IsReducedComposite Y W V) (hQ : IsReducedComposite X V Q) : P.Isomorphic Q :=
  isReducedComposite_assoc hφ hψ hU hP hV hQ

end Families

end HamiltonianReductionSanity

open HopfAlgebra MvPolynomial HamiltonianWitness HamiltonianAlgebra

namespace Supplements

/-- Example. The multiplicative group `G` acts on two planes with the brackets `{x, y} = 1` and
`{u, v} = 1` by moment maps `x y` and `u v`.  The zero locus of `x y + u v` divided by `G`, in both
senses, is the quadric cone `a b + c² = 0` with the brackets of `𝔰𝔩₂`. -/
theorem composite_planes_cone : ∃ (G : ComplexAlgebraicGroup) (ξ : G.LieAlg)
    (X Y Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G))
    (x y : X.carrier) (u v : Y.carrier) (a b c : Z.carrier),
    Nonempty (G.functions ≃ₐc[ℂ] LaurentPolynomial ℂ) ∧
    IsComposite X Y Z ∧ IsReducedComposite X Y Z ∧
    Function.Bijective (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] X.carrier) ∧
    X.poisson.bracket x y = 1 ∧ (X.action (.inr ())).comoment ξ = x * y ∧
    Function.Bijective (aeval ![u, v] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Y.carrier) ∧
    Y.poisson.bracket u v = 1 ∧ (Y.action (.inl ())).comoment ξ = u * v ∧
    Function.Surjective (aeval ![a, b, c] : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Z.carrier) ∧
    RingHom.ker (aeval ![a, b, c] : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Z.carrier) =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2} ∧
    Z.poisson.bracket a b = -2 * c ∧ Z.poisson.bracket c a = -a ∧ Z.poisson.bracket c b = b := by
  obtain ⟨W, hW, a, b, c, h⟩ := HamiltonianReductionSanity.isReducedComposite_planes_cone
  have hb : Function.Bijective (aeval ![MvPolynomial.X 0, MvPolynomial.X 1] :
      MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := by
    have : (aeval ![MvPolynomial.X 0, MvPolynomial.X 1] :
        MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) = AlgHom.id ℂ _ :=
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
    rw [this]
    exact Function.bijective_id
  have hbr : planePoisson.bracket (MvPolynomial.X 0) (MvPolynomial.X 1) = 1 := by
    simp [PoissonPlane.planeBracket_apply]
  have hm : planeComoment (tangent 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [planeComoment_apply, toForm_tangent, one_smul]
  exact ⟨multiplicativeGroup, tangent 1, planeFrom, planeTo, W, MvPolynomial.X 0, MvPolynomial.X 1,
    MvPolynomial.X 0, MvPolynomial.X 1, a, b, c, ⟨BialgEquiv.refl ℂ _⟩,
    (isReducedComposite_iff_isComposite
      HamiltonianReductionSanity.momentIdeal_planes_isRadical W).1 hW, hW,
    hb, hbr, hm, hb, hbr, hm, h⟩

end Supplements

end
