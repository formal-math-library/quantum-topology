import Canon.ClassicalLanglands.DModule.OrderFiltration
import Canon.DerivedGeometry.DifferentialOperatorSheaf.Sanity
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.FurtherNotions.PrincipalSymbol.CotangentFunctions
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates

/-!
# Tests for the order filtration and the graded ring of differential operators

On an affine open the order is Grothendieck's order of the action on the functions; on a
quasi-compact open every operator has some order; and on an affine open with coordinates
`x₁, …, xₙ` the graded ring is the polynomial ring `O(U)[ξ₁, …, ξₙ]` on the symbols of the
coordinate derivations. On the affine line `d/dx` has order one and not zero. On every affine open
of a smooth scheme over an algebraically closed field of characteristic zero the graded ring is the
ring of regular functions on the cotangent bundle, and the principal symbol is the function given by
iterated commutators.
-/

section

universe u

noncomputable section

namespace ClassicalLanglands.OrderFiltrationTests

open AlgebraicGeometry CategoryTheory DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

theorem mulOn_mem_zero (a : Γ(X.left, U)) : mulOn X U a ∈ orderFiltration X U 0 :=
  fun _ => IsDifferentialOperatorLE.lsmul _

theorem mem_zero_iff {P : differentialOperatorsOn X U} :
    P ∈ orderFiltration X U 0 ↔ ∃ a, P = mulOn X U a :=
  ⟨fun h => ⟨_, DifferentialOperatorSheafTests.eq_mulOn_of_order_zero X U P h⟩,
    fun ⟨a, e⟩ => e ▸ mulOn_mem_zero a⟩

/-- Every operator on a quasi-compact open has some order. -/
theorem exists_mem_of_isCompact (hU : IsCompact (U : Set X.left))
    (P : differentialOperatorsOn X U) : ∃ p, P ∈ orderFiltration X U p :=
  exists_isDifferentialOperatorLE X hU P

/-- On an affine open the order is the order of the operator on the functions of that open. -/
theorem mem_iff_of_isAffineOpen (hU : IsAffineOpen U) {p : ℕ} {P : differentialOperatorsOn X U} :
    P ∈ orderFiltration X U p ↔
      IsDifferentialOperatorLE Γ(X.left, U) p (P.1 ⟨U, le_rfl⟩) := by
  refine ⟨fun h => h ⟨U, le_rfl⟩, fun h => ?_⟩
  induction p generalizing P with
  | zero =>
    refine mem_zero_iff.2 ⟨P.1 ⟨U, le_rfl⟩ 1, evalOperators_injective X hU ?_⟩
    refine Subtype.ext (LinearMap.ext fun s => ?_)
    have e := h s 1
    simp only [smul_eq_mul, mul_one] at e
    change P.1 ⟨U, le_rfl⟩ s = restrictSections X le_rfl (P.1 ⟨U, le_rfl⟩ 1) * s
    rw [restrictSections_self, e, mul_comm]
  | succ n ih =>
    intro V
    refine isDifferentialOperatorLE_of_basis X P.2.1
      (fun T => ∃ g : Γ(X.left, U), T = X.left.basicOpen g)
      (fun W hW x hx => ?_) ?_ V
    · obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hW hx)
      exact ⟨_, hgW, hxg, g, rfl⟩
    rintro ⟨T, hT⟩ ⟨g, rfl⟩ a
    let alg := restrictionAlgebra X hT
    have hloc : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
      hU.isLocalization_basicOpen g
    obtain ⟨⟨a', s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers g) a
    change a * restrictSections X hT s.1 = restrictSections X hT a' at ha
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1
      (IsLocalization.map_units Γ(X.left, X.left.basicOpen g) s)
    change restrictSections X hT s.1 * v = 1 at hv
    let Q : Γ(X.left, U) → differentialOperatorsOn X U :=
      fun b => P * mulOn X U b - mulOn X U b * P
    have hQ : ∀ b, Q b ∈ orderFiltration X U n := fun b => ih (by
      convert h b using 1
      refine LinearMap.ext fun x => ?_
      change P.1 ⟨U, le_rfl⟩ (restrictSections X le_rfl b * x) -
        restrictSections X le_rfl b * P.1 ⟨U, le_rfl⟩ x = _
      simp [restrictSections_self])
    have e : scalarCommutator (P.1 ⟨_, hT⟩) a =
        ((Q a').1 ⟨_, hT⟩ + (-1 : k) • ((Algebra.lsmul k k _ a) * (Q s.1).1 ⟨_, hT⟩)) *
          Algebra.lsmul k k _ v := by
      refine LinearMap.ext fun x => ?_
      change P.1 ⟨_, hT⟩ (a * x) - a * P.1 ⟨_, hT⟩ x =
        (P.1 ⟨_, hT⟩ (restrictSections X hT a' * (v * x)) -
            restrictSections X hT a' * P.1 ⟨_, hT⟩ (v * x)) +
          (-1 : k) • (a * (P.1 ⟨_, hT⟩ (restrictSections X hT s.1 * (v * x)) -
            restrictSections X hT s.1 * P.1 ⟨_, hT⟩ (v * x)))
      rw [← ha, neg_one_smul, mul_assoc a _ (v * x), ← mul_assoc _ v x, hv, one_mul]
      ring
    rw [e]
    exact ((hQ a' _).add (((((IsDifferentialOperatorLE.lsmul a).comp (hQ s.1 _)).mono
      (Nat.zero_add n).le).smul (-1 : k)))).comp (IsDifferentialOperatorLE.lsmul v)

theorem principalSymbol_congr {p q : ℕ} (e : p = q) {P Q : differentialOperatorsOn X U}
    (e' : P = Q) (hP : P ∈ orderFiltration X U p) (hQ : Q ∈ orderFiltration X U q) :
    principalSymbol P hP = principalSymbol Q hQ := by
  subst e e'
  rfl

/-- A symbol of degree `p` vanishes exactly when the operator has order less than `p`. -/
theorem principalSymbol_eq_zero_iff {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) :
    principalSymbol P hP = 0 ↔ P ∈ belowDegree (orderFiltration X U) p := by
  rw [principalSymbol, gradedClass, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h => ?_, fun h q => ?_⟩
  · have := h p
    rwa [reesMonomial, Polynomial.coeff_monomial, if_pos rfl] at this
  · rw [reesMonomial, Polynomial.coeff_monomial]
    split_ifs with hq
    · exact hq ▸ h
    · exact zero_mem _

/-- The class of a polynomial in the graded ring is the sum of the principal symbols of its
coefficients; in particular the principal symbols span the graded ring. -/
theorem mk_eq_sum_principalSymbol
    (f : reesSubring (orderFiltration_isCommutatorFiltration (X := X) (U := U))) :
    (Ideal.Quotient.mk _ f : SymbolRing X U) =
      ∑ p ∈ f.1.support, principalSymbol (f.1.coeff p) (f.2 p) := by
  refine (congrArg _ (Subtype.ext ?_)).trans (map_sum (Ideal.Quotient.mk _)
    (fun p => reesMonomial _ (f.1.coeff p) (f.2 p)) f.1.support)
  rw [AddSubmonoidClass.coe_finsetSum]
  exact f.1.as_sum_support

/-- Symbols of functions are symbols of degree zero. -/
theorem functionSymbol_eq (a : Γ(X.left, U)) :
    functionSymbol X U a = principalSymbol (mulOn X U a) (mulOn_mem_zero a) :=
  congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (Eq.symm (Polynomial.monomial_zero_left (a := mulOn X U a))))

end Ring

section NormalForm

open MvPolynomial

variable {R D : Type u} [CommRing R] [Ring D] {σ : Type*} {F : ℕ → AddSubgroup D}
  (hF : IsCommutatorFiltration F) (nf : MvPolynomial σ R ≃+ D)
  (hnf : ∀ (p : ℕ) (s : MvPolynomial σ R), nf s ∈ F p ↔ s.totalDegree ≤ p)
  (ψ : MvPolynomial σ R →+* GradedQuotient hF)
  (hψ : ∀ (α : σ →₀ ℕ) (a : R), ∃ h : nf (monomial α a) ∈ F α.degree,
    ψ (monomial α a) = gradedClass hF (nf (monomial α a)) h)

include hψ in
theorem exists_rees_lift (s : MvPolynomial σ R) :
    ∃ f : reesSubring hF, Ideal.Quotient.mk _ f = ψ s ∧
      ∀ p, f.1.coeff p = nf (homogeneousComponent p s) := by
  induction s using MvPolynomial.induction_on' with
  | monomial α a =>
    obtain ⟨h, e⟩ := hψ α a
    refine ⟨reesMonomial hF _ h, e.symm, fun p => ?_⟩
    rw [reesMonomial, Polynomial.coeff_monomial,
      homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · exact (map_zero _).symm
  | add p q hp hq =>
    obtain ⟨f, hf, hf'⟩ := hp
    obtain ⟨g, hg, hg'⟩ := hq
    exact ⟨f + g, by rw [map_add, map_add, hf, hg], fun i => by
      rw [Subring.coe_add, Polynomial.coeff_add, hf', hg', map_add, map_add]⟩

include hnf hψ in
theorem bijective_of_normalForm : Function.Bijective ψ := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun y => ?_⟩
  · obtain ⟨f, hf, hf'⟩ := exists_rees_lift hF nf ψ hψ s
    rw [hs, Ideal.Quotient.eq_zero_iff_mem] at hf
    rw [← sum_homogeneousComponent s]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp := hf p
    rw [hf'] at hp
    rcases p with _ | p
    · exact nf.map_eq_zero_iff.1 hp
    · by_contra h0
      exact absurd (((homogeneousComponent_isHomogeneous (p + 1) s).totalDegree h0).symm.le.trans
        ((hnf _ _).1 hp)) (by omega)
  · have key : ∀ (p : ℕ) (P : D) (hP : P ∈ F p), ∃ s, ψ s = gradedClass hF P hP := fun p P hP => by
      obtain ⟨s, rfl⟩ := nf.surjective P
      obtain ⟨f, hf, hf'⟩ := exists_rees_lift hF nf ψ hψ (homogeneousComponent p s)
      refine ⟨homogeneousComponent p s,
        hf.symm.trans ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 fun q => ?_)⟩
      rw [AddSubgroupClass.coe_sub, Polynomial.coeff_sub, hf', reesMonomial,
        Polynomial.coeff_monomial,
        homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous p s)]
      rcases eq_or_ne p q with rfl | hpq
      · rw [if_pos rfl, if_pos rfl, ← map_sub]
        rcases p with _ | p
        · change nf _ = 0
          rw [nf.map_eq_zero_iff]
          rw [hnf, Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at hP
          rw [homogeneousComponent_zero, ← hP, sub_self]
        · refine (hnf _ _).2 (Finset.sup_le fun α hα => ?_)
          rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hα
          have hle : α.degree ≠ p + 1 := fun e => by simp [e] at hα
          rw [if_neg hle, zero_sub, neg_ne_zero] at hα
          have hdeg := (le_totalDegree (mem_support_iff.2 hα)).trans ((hnf _ _).1 hP)
          rw [Finsupp.degree_apply] at hle
          simp only [Finsupp.sum] at hdeg ⊢
          omega
      · rw [if_neg hpq.symm, if_neg hpq, map_zero, sub_zero]
        exact zero_mem _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    choose s hs using fun p => key p _ (f.2 p)
    refine ⟨∑ p ∈ f.1.support, s p, ?_⟩
    rw [map_sum]
    simp only [hs, gradedClass]
    rw [← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact f.1.as_sum_support.symm

end NormalForm

section Coordinates

open MvPolynomial

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} {n : ℕ} (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin n))

theorem monomialHom_congr {D : Type u} [Ring D] {op op' : Fin n → D} (e : op = op')
    (h : ∀ i j, Commute (op i) (op j)) (h' : ∀ i j, Commute (op' i) (op' j)) :
    DifferentialFrame.monomialHom op h = DifferentialFrame.monomialHom op' h' := by
  subst e
  rfl

/-- The evaluation on `U` of an operator in normal form is the operator of the polynomial. -/
theorem eval_nf (s : MvPolynomial (Fin n) Γ(X.left, U)) :
    (evalOperators X hU.isCompact ((differentialFrameOn X hU c).nf s)).1 = c.operator s := by
  let e := AlgEquiv.ofBijective (evalOperators X hU.isCompact) (evalOperators_bijective X hU c)
  have hop : ∀ i, e ((differentialFrameOn X hU c).op i) = c.derivOperator i :=
    fun i => e.apply_symm_apply _
  induction s using MvPolynomial.induction_on' with
  | monomial α a =>
    have hm : e ((differentialFrameOn X hU c).opMonomial α) =
        c.differentialFrame.opMonomial α := by
      refine (DifferentialFrame.map_monomialHom (D := differentialOperatorsOn X U)
        (E := differentialOperators k Γ(X.left, U)) e.toRingEquiv.toRingHom _ _ _).trans ?_
      exact DFunLike.congr_fun (monomialHom_congr (funext hop) _ _) _
    have ha : e ((differentialFrameOn X hU c).coeff a) = c.differentialFrame.coeff a :=
      e.apply_symm_apply _
    rw [DifferentialFrame.nf_monomial]
    change (e _).1 = _
    rw [map_mul, hm, ha, ← DifferentialFrame.nf_monomial]
    exact c.coe_normalFormHom _
  | add p q hp hq => rw [map_add, map_add, map_add, AddMemClass.coe_add, hp, hq]

/-- In coordinates the operators of order at most `p` are those of polynomials of degree at
most `p`. -/
theorem nf_mem_iff {p : ℕ} (s : MvPolynomial (Fin n) Γ(X.left, U)) :
    (differentialFrameOn X hU c).nf s ∈ orderFiltration X U p ↔ s.totalDegree ≤ p := by
  rw [mem_iff_of_isAffineOpen hU]
  have e := eval_nf hU c s
  rw [evalOperators_apply] at e
  rw [e, c.isDifferentialOperatorLE_iff]
  exact ⟨fun ⟨t, ht, hts⟩ => c.operator_injective hts ▸ ht, fun h => ⟨s, h, rfl⟩⟩

theorem op_mem (i : Fin n) :
    (differentialFrameOn X hU c).op i ∈ orderFiltration X U 1 := by
  rw [← DifferentialFrame.nf_X, nf_mem_iff, MvPolynomial.X]
  exact (totalDegree_monomial_le _ _).trans (Finsupp.degree_single _ _).le

/-- The map `O(U)[ξ₁, …, ξₙ] → gr D(U)`, `ξᵢ` going to the symbol of the `i`-th derivation. -/
def symbolPolynomialMap : MvPolynomial (Fin n) Γ(X.left, U) →+* SymbolRing X U :=
  eval₂Hom (functionSymbol X U) fun i => principalSymbol _ (op_mem hU c i)

theorem symbolPolynomialMap_X (i : Fin n) :
    symbolPolynomialMap hU c (MvPolynomial.X i) = principalSymbol _ (op_mem hU c i) :=
  eval₂Hom_X' _ _ _

theorem symbolPolynomialMap_C (a : Γ(X.left, U)) :
    symbolPolynomialMap hU c (C a) = principalSymbol (mulOn X U a) (mulOn_mem_zero a) :=
  (eval₂Hom_C _ _ _).trans (functionSymbol_eq a)

theorem symbolPolynomialMap_monomial (α : Fin n →₀ ℕ) (a : Γ(X.left, U)) :
    ∃ h : (differentialFrameOn X hU c).nf (monomial α a) ∈ orderFiltration X U α.degree,
      symbolPolynomialMap hU c (monomial α a) =
        principalSymbol ((differentialFrameOn X hU c).nf (monomial α a)) h := by
  induction hd : α.degree generalizing α with
  | zero =>
    obtain rfl : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hd
    have he : (differentialFrameOn X hU c).nf (monomial 0 a) = mulOn X U a :=
      (DifferentialFrame.nf_C _ a).trans (coe_differentialFrameOn_coeff X hU c a)
    refine ⟨(nf_mem_iff hU c _).2 ((totalDegree_monomial_le _ _).trans (by simp)), ?_⟩
    exact (symbolPolynomialMap_C hU c a).trans (principalSymbol_congr rfl he.symm _ _)
  | succ d ih =>
    obtain ⟨β, i, rfl⟩ := DifferentialFrame.exists_eq_add_single
      (fun h0 : α = 0 => by simp [h0] at hd)
    have hβ : β.degree = d := by simpa using hd
    obtain ⟨h, e⟩ := ih β hβ
    have hm : monomial (β + Finsupp.single i 1) a = monomial β a * MvPolynomial.X i := by
      rw [MvPolynomial.X, monomial_mul, mul_one]
    have he : (differentialFrameOn X hU c).nf (monomial (β + Finsupp.single i 1) a) =
        (differentialFrameOn X hU c).nf (monomial β a) * (differentialFrameOn X hU c).op i := by
      rw [hm, DifferentialFrame.nf_mul_X]
    have hmem := mul_mem_orderFiltration h (op_mem hU c i)
    refine ⟨he.symm ▸ hmem, ?_⟩
    calc symbolPolynomialMap hU c (monomial (β + Finsupp.single i 1) a)
        = symbolPolynomialMap hU c (monomial β a) *
            symbolPolynomialMap hU c (MvPolynomial.X i) :=
          (congrArg (fun s => symbolPolynomialMap hU c s) hm).trans
            ((symbolPolynomialMap hU c).map_mul (monomial β a) (MvPolynomial.X i))
      _ = principalSymbol _ h * principalSymbol _ (op_mem hU c i) :=
          congrArg₂ (· * ·) e (symbolPolynomialMap_X hU c i)
      _ = principalSymbol _ hmem := principalSymbol_mul h _
      _ = _ := principalSymbol_congr rfl he.symm _ _

/-- On an affine open with coordinates `gr D_X(U)` is the polynomial ring on the symbols of the
coordinate derivations: `Spec gr D_X(U)` is the cotangent bundle `U × 𝔸ⁿ`. -/
theorem symbolPolynomialMap_bijective : Function.Bijective (symbolPolynomialMap hU c) :=
  bijective_of_normalForm _ (differentialFrameOn X hU c).nf (fun _ _ => nf_mem_iff hU c _) _
    fun α a => symbolPolynomialMap_monomial hU c α a

end Coordinates

section AffineSpace

open MvPolynomial DifferentialOperatorSheafTests

/-- On affine `n`-space over a field of characteristic zero the graded ring is the polynomial ring
in `ξ₁, …, ξₙ` over the functions `K[x₁, …, xₙ]`: a function is the symbol of the multiplication by
it, in degree zero, and `ξᵢ` is the symbol of the `i`-th partial derivative, in degree one. -/
theorem exists_ringEquiv_affineSpace (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ∃ e : MvPolynomial (Fin n) (MvPolynomial (Fin n) K) ≃+*
        SymbolRing (specOver K (MvPolynomial (Fin n) K)) ⊤,
      let ι := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))).inv.hom
      (∀ f, ∃ (P : differentialOperatorsOn (specOver K (MvPolynomial (Fin n) K)) ⊤)
        (h : P ∈ orderFiltration _ ⊤ 0), e (C f) = principalSymbol P h ∧
          ∀ g, P.1 ⟨⊤, le_rfl⟩ (ι g) = ι (f * g)) ∧
      ∀ i, ∃ (P : differentialOperatorsOn (specOver K (MvPolynomial (Fin n) K)) ⊤)
        (h : P ∈ orderFiltration _ ⊤ 1), e (X i) = principalSymbol P h ∧
          ∀ g, P.1 ⟨⊤, le_rfl⟩ (ι g) = ι (pderiv i g) := by
  let c := affineSpaceCoordinates K n
  have hU : IsAffineOpen (⊤ : (specOver K (MvPolynomial (Fin n) K)).left.Opens) :=
    isAffineOpen_top (Spec (CommRingCat.of (MvPolynomial (Fin n) K)))
  refine ⟨(mapEquiv (Fin n) (functionsOnSpec K (MvPolynomial (Fin n) K)).toRingEquiv).trans
    (RingEquiv.ofBijective _ (symbolPolynomialMap_bijective hU c)), fun f => ?_, fun i => ?_⟩
  · refine ⟨mulOn _ ⊤ (functionsOnSpec K _ f), mulOn_mem_zero _, ?_, fun g => ?_⟩
    · exact (congrArg (symbolPolynomialMap hU c) (map_C _ f)).trans (symbolPolynomialMap_C hU c _)
    · exact (mulOn_apply_self _ _).trans (map_mul (functionsOnSpec K _) f g).symm
  · refine ⟨_, op_mem hU c i, ?_, fun g => ?_⟩
    · exact (congrArg (symbolPolynomialMap hU c) (map_X _ i)).trans (symbolPolynomialMap_X hU c i)
    · exact (congrArg (fun P : differentialOperators K _ => P.1 (functionsOnSpec K _ g))
        ((AlgEquiv.ofBijective _ (evalOperators_bijective _ hU c)).apply_symm_apply
          (c.derivOperator i))).trans (affineSpaceCoordinates_deriv K n i g)

end AffineSpace

section AffineLine

open DifferentialOperatorSheafTests

variable (k : Type u) [CommRing k]

/-- `d/dx` on the affine line has order one. -/
theorem derivative_mem_one : derivationOperator (Polynomial.derivative' (R := k)) ∈
    orderFiltration (specOver k (Polynomial k)) ⊤ 1 :=
  fun V a b m => germ_injective fun x => by
    change localDerivation _ (germ a x * (germ b x * germ m x)) -
        germ a x * localDerivation _ (germ b x * germ m x) =
      germ b x * (localDerivation _ (germ a x * germ m x) - germ a x * localDerivation _ (germ m x))
    simp only [localDerivation_mul]
    ring

/-- `d/dx` on the affine line does not have order zero. -/
theorem derivative_not_mem_zero [Nontrivial k] :
    derivationOperator (Polynomial.derivative' (R := k)) ∉
    orderFiltration (specOver k (Polynomial k)) ⊤ 0 := by
  intro h
  have e := eq_mulOn_of_order_zero (specOver k (Polynomial k)) ⊤ _ h
  have hd := derivationOperator_apply (k := k) (A := Polynomial k) Polynomial.derivative'
  have h1 : (derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative').1
      ⟨⊤, le_rfl⟩ 1 = 0 := by
    simpa using hd 1
  rw [h1, map_zero] at e
  have h2 := hd Polynomial.X
  rw [e] at h2
  have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom h2
  simp at h3

/-- The symbol `ξ` of `d/dx` in degree one is not zero. -/
theorem principalSymbol_derivative_ne_zero [Nontrivial k]
    (h : derivationOperator (Polynomial.derivative' (R := k)) ∈
      orderFiltration (specOver k (Polynomial k)) ⊤ 1) :
    principalSymbol _ h ≠ 0 :=
  fun h0 => derivative_not_mem_zero k ((principalSymbol_eq_zero_iff h).1 h0)

end AffineLine

section Cotangent

open FurtherNotions.PrincipalSymbol

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] {U : X.left.Opens}

/-- Over an affine open set `U` the graded ring is the ring of regular functions on the cotangent
bundle `T*U`, and the principal symbol of an operator `P` of order at most `p` takes at the covector
`df(x)` the value at `x` of `(1 / p!) [… [[P, f], f] …, f]`, with `p` commutators. -/
theorem exists_ringEquiv_cotangentFunctions (hU : IsAffineOpen U) :
    ∃ e : SymbolRing X U ≃+* cotangentFunctions X U,
      ∀ (p : ℕ) (P : differentialOperatorsOn X U) (hP : P ∈ orderFiltration X U p)
        (x : Γ(X.left, U) →ₐ[k] k) (f : Γ(X.left, U)),
        (e (principalSymbol P hP)).1 (differentialAt x f) =
          (p.factorial : k)⁻¹ * x ((fun Q => scalarCommutator Q f)^[p] (P.1 ⟨U, le_rfl⟩) 1) := by
  have key : ∀ (p : ℕ) (Q : Module.End k Γ(X.left, U)) (f : Γ(X.left, U)),
      commutatorForm p Q (fun _ => f) = (fun Q => scalarCommutator Q f)^[p] Q 1 := by
    intro p
    induction p with
    | zero => exact fun _ _ => rfl
    | succ p ih => exact fun Q f => ih _ f
  refine ⟨symbolRingEquiv hU, fun p P hP x f => ?_⟩
  rw [symbolRingEquiv_principalSymbol, key]

end Cotangent

end ClassicalLanglands.OrderFiltrationTests

end

end
