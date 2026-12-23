import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DiagonalPairs
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.LocalFrame.DiagonalIdeal
import Canon.Lemmas.ClassicalLanglands.SixOperations.BidifferentialStalk
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame

/-!
# The diagonal pairs of a chart

On a chart the first component of a diagonal pair before multiplication is the second after it,
and the differences of the coordinates form a regular sequence in the stalks of the sheaf of pairs
of operators.

## Main results

* `ClassicalLanglands.mulPrecomp_pairsFst`
* `ClassicalLanglands.mem_of_coordDifference_mul_mem`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace DifferentialFrame

/-- A function that is no zero divisor modulo other functions is none modulo their combinations
of operators. -/
theorem mem_of_coeff_mul_mem {R D : Type*} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) {ι : Type*} (a : ι → R) (b : R)
    (h : ∀ q, b * q ∈ Ideal.span (Set.range a) → q ∈ Ideal.span (Set.range a)) {E : D}
    (hE : Φ.coeff b * E ∈ ⨆ l, (AddMonoidHom.mulLeft (Φ.coeff (a l))).range) :
    E ∈ ⨆ l, (AddMonoidHom.mulLeft (Φ.coeff (a l))).range := by
  let I := Ideal.span (Set.range a)
  have hI : ∀ P ∈ ⨆ l, (AddMonoidHom.mulLeft (Φ.coeff (a l))).range,
      ∀ α, (Φ.nf.symm P).coeff α ∈ I := fun P hP α => by
    induction hP using AddSubgroup.iSup_induction' with
    | hp l P hP =>
      obtain ⟨z, rfl⟩ := hP
      obtain ⟨s, rfl⟩ := Φ.nf.surjective z
      rw [AddMonoidHom.coe_mulLeft, ← Φ.nf_C_mul, AddEquiv.symm_apply_apply,
        MvPolynomial.coeff_C_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
    | h1 => simp
    | hadd P Q _ _ hP hQ => rw [map_add, MvPolynomial.coeff_add]; exact add_mem hP hQ
  have hD : ∀ q ∈ I, ∀ z, Φ.coeff q * z ∈ ⨆ l, (AddMonoidHom.mulLeft (Φ.coeff (a l))).range :=
    fun q hq => by
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨l, rfl⟩ := hq
        exact fun z => AddSubgroup.mem_iSup_of_mem l ⟨z, rfl⟩
      | zero => simp
      | add p q _ _ hp hq => exact fun z => by rw [map_add, add_mul]; exact add_mem (hp z) (hq z)
      | smul r q _ hq =>
        exact fun z => by rw [smul_eq_mul, mul_comm, map_mul, mul_assoc]; exact hq _
  obtain ⟨s, rfl⟩ := Φ.nf.surjective E
  have hs : ∀ α, s.coeff α ∈ I := fun α => h _ (by
    have := hI _ hE α
    rwa [← Φ.nf_C_mul, AddEquiv.symm_apply_apply, MvPolynomial.coeff_C_mul] at this)
  rw [s.as_sum, map_sum]
  exact AddSubgroup.sum_mem _ fun α _ => by rw [nf_monomial]; exact hD _ (hs α) _

/-- The difference of a coordinate on the two factors as operators. -/
theorem prodCoeff_coordDifference {k A D : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D]
    [Algebra k D] {n : ℕ} (Φ : DifferentialFrame A D n)
    (hk : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c) (x : Fin n → A) (l : Fin n) :
    prodCoeff hk hk (coordDifference x l) =
      Φ.coeff (x l) ⊗ₜ[k] 1 - 1 ⊗ₜ[k] Φ.coeff (x l) := by
  rw [coordDifference, map_sub, prodCoeff_tmul, prodCoeff_tmul, map_one]

end DifferentialFrame

namespace RingHom

/-- Ring maps carry combinations from the left to combinations of the images. -/
theorem mem_iSup_range_mulLeft {A B ι : Type*} [Ring A] [Ring B] (φ : A →+* B) (a : ι → A)
    (b : ι → B) (hab : ∀ l, φ (a l) = b l) {E : A}
    (hE : E ∈ ⨆ l, (AddMonoidHom.mulLeft (a l)).range) :
    φ E ∈ ⨆ l, (AddMonoidHom.mulLeft (b l)).range := by
  induction hE using AddSubgroup.iSup_induction' with
  | hp l E hE =>
    obtain ⟨z, rfl⟩ := hE
    exact AddSubgroup.mem_iSup_of_mem l
      ⟨φ z, ((map_mul φ (a l) z).trans (congrArg (· * _) (hab l))).symm⟩
  | h1 => rw [map_zero]; exact zero_mem _
  | hadd E F _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

end RingHom

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- An operator acting on multiplication as a pair of operators. -/
abbrev IsMulPair (p : BiOperators X U × differentialOperatorsOn X U) : Prop :=
  mulPrecomp U p.1 = bidifferentialPostcomp p.2 (bidifferentialMul X U)

theorem isMulPair_functionPair (b : Γ(X.left, U) ⊗[k] Γ(X.left, U)) :
    IsMulPair ((differentialFrameOn X hU c).functionPair
      (differentialFrameOn_coeff_algebraMap hU c) b) := by
  induction b using TensorProduct.induction_on with
  | zero =>
    rw [RingHom.map_zero]
    exact (LinearMap.map_zero _).trans
      (LinearMap.congr_fun (map_zero bidifferentialPostcomp) _).symm
  | add b b' hb hb' =>
    rw [RingHom.map_add]
    exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hb hb').trans
      (LinearMap.congr_fun (map_add bidifferentialPostcomp _ _) _).symm)
  | tmul f g =>
    refine Bidifferential.ext fun V a b => ?_
    refine Eq.trans (b := restrictSections X V.2 f * a * (restrictSections X V.2 g * b)) ?_
      (Eq.trans ?_ (congrArg (fun e : differentialOperatorsOn X U => e.1 V (a * b))
        ((congrArg _ (Algebra.TensorProduct.lmul'_apply_tmul f g)).trans
          (coe_differentialFrameOn_coeff X hU c (f * g)))).symm)
    · refine Eq.trans (congrArg (fun E => (mulPrecomp U E).1 V a b)
        (DifferentialFrame.prodCoeff_tmul _ _ f g)) ?_
      rw [mulPrecomp_tmul_apply, coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff]
      rfl
    · change _ = restrictSections X V.2 (f * g) * (a * b)
      rw [map_mul]
      ring

theorem isMulPair_opPair (i : Fin n) :
    IsMulPair ((differentialFrameOn X hU c).opPair (k := k) i) := by
  refine Bidifferential.ext fun V a b => ?_
  change (mulPrecomp U ((differentialFrameOn X hU c).biOp i)).1 V a b =
    ((differentialFrameOn X hU c).op i).1 V (a * b)
  refine (congrArg (fun Ψ : Bidifferential X U => Ψ.1 V a b)
    ((mulPrecomp U).map_add _ _)).trans ?_
  change (mulPrecomp U (_ ⊗ₜ[k] 1)).1 V a b + (mulPrecomp U (1 ⊗ₜ[k] _)).1 V a b = _
  rw [mulPrecomp_tmul_apply, mulPrecomp_tmul_apply, frameOp_mem_vectorFields hU c i V a b]
  change ((differentialFrameOn X hU c).op i).1 V a * b +
    a * ((differentialFrameOn X hU c).op i).1 V b = _
  ring

omit [CharZero k] in
theorem IsMulPair.mul {p q : BiOperators X U × differentialOperatorsOn X U}
    (hp : IsMulPair p) (hq : IsMulPair q) : IsMulPair (p * q) :=
  (LinearMap.congr_fun (bidifferentialPrecomp_mul U p.1 q.1) _).trans
    (((congrArg (bidifferentialPrecomp U q.1) hp).trans
      ((LinearMap.congr_fun (bidifferentialPostcomp_precomp p.2 q.1) _).symm.trans
        (congrArg (bidifferentialComp p.2) hq))).trans
      (LinearMap.congr_fun (map_mul bidifferentialPostcomp p.2 q.2) _).symm)

omit [CharZero k] in
theorem isMulPair_one : IsMulPair (1 : BiOperators X U × differentialOperatorsOn X U) :=
  Bidifferential.ext fun V a b =>
    (congrArg (fun E : BiOperators X U => (mulPrecomp U E).1 V a b)
      Algebra.TensorProduct.one_def).trans (mulPrecomp_tmul_apply 1 1 V a b)

omit [CharZero k] in
theorem isMulPair_closure {S : Set (BiOperators X U × differentialOperatorsOn X U)}
    (hS : ∀ p ∈ S, IsMulPair p) {p : BiOperators X U × differentialOperatorsOn X U}
    (hp : p ∈ Subring.closure S) : IsMulPair p := by
  induction hp using Subring.closure_induction with
  | mem p hp => exact hS p hp
  | zero =>
    exact (LinearMap.map_zero _).trans
      (LinearMap.congr_fun (map_zero bidifferentialPostcomp) _).symm
  | one => exact isMulPair_one
  | add p q _ _ hp hq =>
    exact (LinearMap.map_add _ _ _).trans ((congrArg₂ (· + ·) hp hq).trans
      (LinearMap.congr_fun (map_add bidifferentialPostcomp p.2 q.2) _).symm)
  | neg p _ hp =>
    exact (LinearMap.map_neg _ _).trans ((congrArg Neg.neg hp).trans
      (LinearMap.congr_fun (map_neg bidifferentialPostcomp p.2) _).symm)
  | mul p q _ _ hp hq => exact hp.mul hq

/-- **A diagonal pair before multiplication is its second component after it.** -/
theorem mulPrecomp_pairsFst
    (z : (differentialFrameOn X hU c).diagonalPairs (differentialFrameOn_coeff_algebraMap hU c)) :
    mulPrecomp U ((differentialFrameOn X hU c).pairsFst
        (differentialFrameOn_coeff_algebraMap hU c) z) =
      bidifferentialPostcomp ((differentialFrameOn X hU c).pairsSnd
        (differentialFrameOn_coeff_algebraMap hU c) z) (bidifferentialMul X U) :=
  isMulPair_closure (p := z.1) (by
    rintro _ (⟨b, rfl⟩ | ⟨i, rfl⟩)
    exacts [isMulPair_functionPair hU c b, isMulPair_opPair hU c i]) z.2

omit [CharZero k] in
/-- The coordinate differences as operators. -/
abbrev coordDifferenceOperator (l : Fin n) : BiOperators X U :=
  mulOn X U (c.coord l) ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U (c.coord l)

/-- The first component of the coordinate differences among the diagonal pairs. -/
theorem pairsFst_coordDifference (l : Fin n) :
    (differentialFrameOn X hU c).pairsFst (differentialFrameOn_coeff_algebraMap hU c)
        ((differentialFrameOn X hU c).diagonalFunctions (differentialFrameOn_coeff_algebraMap hU c)
          (DifferentialFrame.coordDifference c.coord l)) =
      coordDifferenceOperator c l := by
  refine (DifferentialFrame.pairsFst_diagonalFunctions _ _ _).trans
    ((DifferentialFrame.prodCoeff_coordDifference _ _ _ _).trans ?_)
  exact congrArg₂ (fun e e' : differentialOperatorsOn X U => e ⊗ₜ[k] 1 - 1 ⊗ₜ[k] e')
    (coe_differentialFrameOn_coeff X hU c _) (coe_differentialFrameOn_coeff X hU c _)

/-- The coordinate differences of a basic open in the product frame. -/
theorem prod_coeff_diagonalDifference (g : Γ(X.left, U)) (l : Fin n) :
    (DifferentialFrame.prod
      (differentialFrameOn_coeff_algebraMap (hU.basicOpen g) (basicOpenCoordinates X hU g c))
      (differentialFrameOn_coeff_algebraMap (hU.basicOpen g)
        (basicOpenCoordinates X hU g c))).coeff
      ((basicOpenCoordinates X hU g c).diagonalDifference l) =
      restrictBiOperators X (X.left.basicOpen_le g) (coordDifferenceOperator c l) := by
  refine ((DifferentialFrame.prodCoeff_coordDifference _ _
    (basicOpenCoordinates X hU g c).coord l).trans ?_).trans
    (restrictBiOperators_mulOn_sub (X.left.basicOpen_le g) (c.coord l)).symm
  exact congrArg₂ (fun e e' : differentialOperatorsOn X (X.left.basicOpen g) =>
    e ⊗ₜ[k] 1 - 1 ⊗ₜ[k] e')
    (coe_differentialFrameOn_coeff X (hU.basicOpen g) _ _)
    (coe_differentialFrameOn_coeff X (hU.basicOpen g) _ _)

omit [CharZero k] in
/-- Restriction of pairs of operators is compatible with composition. -/
theorem restrictBiOperators_restrictBiOperators {A B C : X.left.Opens} (h₁ : B ≤ A) (h₂ : C ≤ B)
    (E : BiOperators X A) :
    restrictBiOperators X h₂ (restrictBiOperators X h₁ E) =
      restrictBiOperators X (h₂.trans h₁) E :=
  (ConcreteCategory.congr_hom ((biOperatorPresheaf X).map_comp
    (homOfLE h₁).op (homOfLE h₂).op) E).symm

omit [CharZero k] in
/-- Pairs with the same germ agree near the point. -/
theorem exists_restrictBiOperators_eq {V V' : X.left.Opens} {x : X.left} (hx : x ∈ V)
    (hx' : x ∈ V') (E : BiOperators X V) (E' : BiOperators X V')
    (h : biGerm x V hx E = biGerm x V' hx' E') :
    ∃ (W : X.left.Opens) (i : W ≤ V) (i' : W ≤ V'),
      x ∈ W ∧ restrictBiOperators X i E = restrictBiOperators X i' E' := by
  obtain ⟨W₁, hxW₁, i₁, i₂, e₁⟩ := TopCat.Presheaf.germ_eq (C := RingCat.{u})
    (biOperatorSheaf X).obj x hx hx' _ _ h
  have e₂ : (toBiOperatorSheaf X).app (op W₁) (restrictBiOperators X i₁.le E) =
      (toBiOperatorSheaf X).app (op W₁) (restrictBiOperators X i₂.le E') :=
    (ConcreteCategory.congr_hom ((toBiOperatorSheaf X).naturality i₁.op) E).trans
      (e₁.trans (ConcreteCategory.congr_hom ((toBiOperatorSheaf X).naturality i₂.op) E').symm)
  obtain ⟨W₂, i₃, hW₂, hxW₂⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left)
    (toBiOperatorSheaf X) _ _ e₂ x hxW₁
  exact ⟨W₂, i₃.le.trans i₁.le, i₃.le.trans i₂.le, hxW₂,
    (restrictBiOperators_restrictBiOperators i₁.le i₃.le E).symm.trans
      (hW₂.trans (restrictBiOperators_restrictBiOperators i₂.le i₃.le E'))⟩

omit [CharZero k] in
/-- Combinations of coordinate differences in the stalk come from a basic open. -/
theorem exists_biGerm_mem {x : X.left} (hx : x ∈ U) {s : Set (Fin n)} {r : biStalk X x}
    (hr : r ∈ ⨆ l : s, (AddMonoidHom.mulLeft
      (biGerm x U hx (coordDifferenceOperator c l.1))).range) :
    ∃ (V : X.left.Opens) (hV : V ≤ U) (hxV : x ∈ V) (E : BiOperators X V),
      E ∈ (⨆ l : s, (AddMonoidHom.mulLeft
        (restrictBiOperators X hV (coordDifferenceOperator c l.1))).range) ∧
        biGerm x V hxV E = r := by
  have hres : ∀ {A B : X.left.Opens} (h₁ : A ≤ U) (h₂ : B ≤ A) (E : BiOperators X A),
      E ∈ (⨆ l : s, (AddMonoidHom.mulLeft
        (restrictBiOperators X h₁ (coordDifferenceOperator c l.1))).range) →
      restrictBiOperators X h₂ E ∈ (⨆ l : s, (AddMonoidHom.mulLeft
        (restrictBiOperators X (h₂.trans h₁) (coordDifferenceOperator c l.1))).range) :=
    fun h₁ h₂ E hE => RingHom.mem_iSup_range_mulLeft (restrictBiOperators X h₂).toRingHom _ _
      (fun l => restrictBiOperators_restrictBiOperators h₁ h₂ _) hE
  induction hr using AddSubgroup.iSup_induction' with
  | hp l r hr =>
    obtain ⟨z, rfl⟩ := hr
    obtain ⟨V, hV, hxV, E, rfl⟩ := exists_biGerm_eq hx z
    exact ⟨V, hV, hxV, restrictBiOperators X hV (coordDifferenceOperator c l.1) * E,
      AddSubgroup.mem_iSup_of_mem l ⟨E, rfl⟩,
      ((biGerm x V hxV).map_mul _ _).trans (congrArg (· * _) (biGerm_res hV hxV _))⟩
  | h1 => exact ⟨U, le_rfl, hx, 0, AddSubgroup.zero_mem _, (biGerm x U hx).map_zero⟩
  | hadd r r' _ _ h₁ h₂ =>
    obtain ⟨V, hV, hxV, E, hE, rfl⟩ := h₁
    obtain ⟨W, hW, hxW, E', hE', rfl⟩ := h₂
    exact ⟨V ⊓ W, inf_le_left.trans hV, ⟨hxV, hxW⟩,
      restrictBiOperators X inf_le_left E + restrictBiOperators X inf_le_right E',
      AddSubgroup.add_mem _ (hres hV inf_le_left E hE) (hres hW inf_le_right E' hE'),
      ((biGerm x (V ⊓ W) ⟨hxV, hxW⟩).map_add _ _).trans (congrArg₂ (· + ·)
        (biGerm_res inf_le_left ⟨hxV, hxW⟩ E) (biGerm_res inf_le_right ⟨hxV, hxW⟩ E'))⟩

variable [Algebra.FiniteType k Γ(X.left, U)]

include hU in
/-- The coordinate differences form a regular sequence on a basic open. -/
theorem mem_of_coordDifferenceOperator_mul_mem (g : Γ(X.left, U)) (j : Fin n)
    {E : BiOperators X (X.left.basicOpen g)}
    (hE : restrictBiOperators X (X.left.basicOpen_le g) (coordDifferenceOperator c j) * E ∈
      ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft
        (restrictBiOperators X (X.left.basicOpen_le g) (coordDifferenceOperator c l.1))).range) :
    E ∈ ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft
        (restrictBiOperators X (X.left.basicOpen_le g) (coordDifferenceOperator c l.1))).range := by
  let c' := basicOpenCoordinates X hU g c
  have : Algebra.FiniteType k Γ(X.left, X.left.basicOpen g) := by
    let := restrictionAlgebra X (X.left.basicOpen_le g)
    have := isScalarTower_restriction X (X.left.basicOpen_le g)
    have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
      hU.isLocalization_basicOpen g
    have : Algebra.FiniteType Γ(X.left, U) Γ(X.left, X.left.basicOpen g) :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) _
    exact Algebra.FiniteType.trans (S := Γ(X.left, U)) inferInstance inferInstance
  simp only [← prod_coeff_diagonalDifference hU c g] at hE ⊢
  refine DifferentialFrame.mem_of_coeff_mul_mem _
    (fun l : {l // l < j} => c'.diagonalDifference l.1) (c'.diagonalDifference j) (fun q hq => ?_) hE
  have : Set.range (fun l : {l // l < j} => c'.diagonalDifference l.1) =
      c'.diagonalDifference '' {l | l < j} := by
    ext; simp
  rw [this] at hq ⊢
  exact c'.mem_of_diagonalDifference_mul_mem j hq

include hU in
/-- **The differences of the coordinates form a regular sequence in the stalks.** -/
theorem mem_of_coordDifference_mul_mem {x : X.left} (hx : x ∈ U) (j : Fin n) (r : biStalk X x)
    (h : biGerm x U hx (coordDifferenceOperator c j) * r ∈
      ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft
        (biGerm x U hx (coordDifferenceOperator c l.1))).range) :
    r ∈ ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft
      (biGerm x U hx (coordDifferenceOperator c l.1))).range := by
  obtain ⟨V₀, hV₀, hxV₀, E₀, rfl⟩ := exists_biGerm_eq hx r
  obtain ⟨V, hV, hxV, E, hE, e⟩ := exists_biGerm_mem c hx (s := {l | l < j}) h
  have e₀ : biGerm x V hxV E =
      biGerm x V₀ hxV₀ (restrictBiOperators X hV₀ (coordDifferenceOperator c j) * E₀) :=
    e.trans ((congrArg (· * _) (biGerm_res hV₀ hxV₀ _).symm).trans
      (map_mul (biGerm x V₀ hxV₀) _ _).symm)
  obtain ⟨W, i, i', hxW, e₁⟩ := exists_restrictBiOperators_eq hxV hxV₀ E _ e₀
  obtain ⟨g, hgW, (hxg : x ∈ X.left.basicOpen g)⟩ :=
    hU.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx
  have e₂ : restrictBiOperators X (hgW.trans i) E =
      restrictBiOperators X (X.left.basicOpen_le g) (coordDifferenceOperator c j) *
        restrictBiOperators X (hgW.trans i') E₀ :=
    (restrictBiOperators_restrictBiOperators i hgW E).symm.trans
      ((congrArg (restrictBiOperators X hgW) e₁).trans
        ((restrictBiOperators_restrictBiOperators i' hgW _).trans
          ((map_mul _ _ _).trans (congrArg (· * _)
            (restrictBiOperators_restrictBiOperators hV₀ (hgW.trans i') _)))))
  have hE' : restrictBiOperators X (hgW.trans i) E ∈ ⨆ l : {l // l < j},
      (AddMonoidHom.mulLeft
        (restrictBiOperators X (X.left.basicOpen_le g) (coordDifferenceOperator c l.1))).range :=
    RingHom.mem_iSup_range_mulLeft (restrictBiOperators X (hgW.trans i)).toRingHom _ _
      (fun l => restrictBiOperators_restrictBiOperators hV (hgW.trans i) _) hE
  rw [e₂] at hE'
  have key := mem_of_coordDifferenceOperator_mul_mem hU c g j hE'
  have hab : ∀ l : {l // l < j}, biGerm x (X.left.basicOpen g) hxg
      (restrictBiOperators X (X.left.basicOpen_le g) (coordDifferenceOperator c l.1)) =
        biGerm x U hx (coordDifferenceOperator c l.1) :=
    fun l => biGerm_res (X.left.basicOpen_le g) hxg _
  exact (biGerm_res (hgW.trans i') hxg E₀) ▸
    RingHom.mem_iSup_range_mulLeft (biGerm x (X.left.basicOpen g) hxg) _ _ hab key

end ClassicalLanglands

end
