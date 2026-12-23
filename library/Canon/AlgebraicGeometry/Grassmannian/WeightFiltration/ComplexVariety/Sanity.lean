/-
Tests for complex algebraic varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.ComplexVariety
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Affine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.DoubledLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.PuncturedLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Rat

/-!
# Tests for complex algebraic varieties

* An algebraic subset of `ℂ^n` is a variety with the Zariski topology.  Its everywhere regular
  functions are the polynomials, and its regular maps are given by polynomials.  On the line the
  Zariski closed sets are the finite sets and the whole line.
* The complex points of a separated scheme of finite type over `ℂ` are a variety.  Its Zariski open
  sets are the complex points of the open subschemes, its regular functions are locally sections of
  the structure sheaf, and morphisms of schemes give regular maps.
* The punctured line is a variety, whose regular functions are the quotients of polynomials:
  `1 / z` is regular there, and the exponential function is not.  The line has a regular map to its
  one-point compactification that sends the origin to infinity.
* Zariski open sets are open in the classical topology, and points are Zariski closed.
* The functions that are regular at a point are continuous there.  They are closed under sums and
  products, and under inverses where they are not zero.
* The classical topology of a variety is Hausdorff.  So the line with two origins is no variety,
  although affine charts cover it.
* A variety is locally compact with a countable basis of open sets.  So the rational numbers are no
  variety, and neither is an uncountable discrete space.
-/

namespace FurtherNotions.ComplexVarietySanity

open ComplexVariety (affine puncturedLine)
open MvPolynomial Topology Set Filter

/-! ## Affine varieties -/

section Affine

variable {n m : ℕ} {V : Set (Fin n → ℂ)} (hV : AffineVariety.IsAlgebraicSet V)
  {W : Set (Fin m → ℂ)} (hW : AffineVariety.IsAlgebraicSet W)

/-- The Zariski closed subsets of an affine variety are the algebraic ones. -/
theorem isOpen_affine_iff {T : Set V} : IsOpen[(affine hV).regular.1] T ↔
    AffineVariety.IsAlgebraicSet (Subtype.val '' Tᶜ) :=
  ComplexVariety.isOpen_affine_iff hV

/-- The functions that are regular everywhere on an affine variety are the polynomials. -/
theorem forall_isRegularAt_affine_iff {z : V → ℂ} : (∀ x, (affine hV).IsRegularAt z x) ↔
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ x : V, z x = eval x.1 P :=
  ⟨fun h => ComplexVariety.exists_eq_eval hV fun x =>
    (ComplexVariety.isRegularAt_affine hV).1 (h x),
    fun ⟨P, hP⟩ x => (ComplexVariety.isRegularAt_affine hV).2 ⟨P, 1, by simp, by simp [hP]⟩⟩

/-- The regular maps of affine varieties are given by polynomials. -/
theorem isRegularMap_affine_iff {ε : V → W} :
    (affine hV).IsRegularMap (affine hW) (fun x => (ε x : OnePoint W)) ↔
      ∃ P : Fin m → MvPolynomial (Fin n) ℂ, ∀ x j, (ε x).1 j = eval x.1 (P j) :=
  ComplexVariety.isRegularMap_affine_iff hV hW

/-- The complex conjugation of the line is not regular. -/
theorem not_isRegularMap_conj (hL : AffineVariety.IsAlgebraicSet (univ : Set (Fin 1 → ℂ))) :
    ¬ (affine hL).IsRegularMap (affine hL) fun x => (⟨star x.1, trivial⟩ : (univ : Set _)) := by
  intro h
  obtain ⟨P, hP⟩ := (isRegularMap_affine_iff hL hL).1 h
  let R : Polynomial ℂ := aeval (fun _ => .X) (P 0)
  have hR (w : ℂ) : R.eval w = star w := by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    simpa [coe_aeval_eq_eval] using (hP ⟨fun _ => w, trivial⟩ 0).symm
  have hX : R = .X := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_)
    rintro _ ⟨n, rfl⟩
    rw [mem_ofPred_eq, hR, Polynomial.eval_X, star_natCast]
  have := hR Complex.I
  rw [hX, Polynomial.eval_X] at this
  exact Complex.I_ne_zero (self_eq_neg.1 (this.trans Complex.conj_I))

end Affine

/-- The complex numbers are a variety, the affine line.  Its Zariski open sets are the empty set and
the sets with finite complement. -/
theorem exists_affineLine : ∃ X : ComplexVariety ℂ, ∀ T : Set ℂ,
    IsOpen[X.regular.1] T ↔ T = ∅ ∨ Tᶜ.Finite := by
  let f (y : ℂ) (_ : Fin 1) : ℂ := y
  have hs : Function.Surjective f := fun v => ⟨v 0, by ext i; rw [Subsingleton.elim i 0]⟩
  let R (z : ℂ → ℂ) (x : ℂ) : Prop := ∃ P Q : MvPolynomial (Fin 1) ℂ, eval (f x) Q ≠ 0 ∧
    ∀ y, eval (f y) Q * z y = eval (f y) P
  have hf : IsRegularChart R univ f := by
    refine ⟨isOpen_univ, IsEmbedding.comp (g := f) (.of_comp (by fun_prop) (continuous_apply 0) .id)
      .subtypeVal, ⟨∅, ?_⟩, by simp [R]⟩
    simpa using hs.range_eq
  refine ⟨.ofRegularAt (R := R) ⟨{univ}, finite_singleton _, sUnion_singleton _, ?_⟩, fun T => ?_⟩
  · rintro _ rfl
    exact ⟨1, f, hf⟩
  refine (hf.isOpen_iff (isGerms_regularSheaf R fun _ => ⟨univ, 1, f, trivial, hf⟩)
    (subset_univ T)).trans ?_
  rw [← compl_eq_univ_sdiff]
  constructor
  · rintro ⟨S, hS⟩
    refine or_iff_not_imp_left.2 fun hT => ?_
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hT
    obtain ⟨P, hP, hPx⟩ : ∃ P ∈ S, eval (f x) P ≠ 0 := by
      by_contra! h
      obtain ⟨y, hy, hyx⟩ := hS.ge h
      have e : y = x := congrFun hyx 0
      exact hy (e ▸ hx)
    have key (y : ℂ) : (aeval (fun _ => Polynomial.X) P : Polynomial ℂ).eval y = eval (f y) P := by
      rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
      simp [f]
    refine (Polynomial.finite_setOfPred_isRoot (p := aeval (fun _ => Polynomial.X) P)
      fun h => hPx ?_).subset fun y hy => ?_
    · rw [← key, h, Polynomial.eval_zero]
    · exact (key y).trans (hS.le (mem_image_of_mem f hy) P hP)
  · rintro (rfl | hT)
    · exact ⟨∅, by simpa using hs.range_eq⟩
    · refine ⟨{∏ a ∈ hT.toFinset, (X 0 - C a)}, ?_⟩
      ext v
      obtain ⟨y, rfl⟩ := hs v
      have hi : Function.Injective f := fun a b h => congrFun h 0
      rw [hi.mem_set_image]
      simp [Finset.prod_eq_zero_iff, sub_eq_zero, f]

/-! ## Schemes -/

section Scheme

open CategoryTheory AlgebraicGeometry StatementNotions.SchemePoints

/-- The complex points of a separated scheme of finite type are a variety.  Its Zariski open sets
are the complex points of the open subschemes, and its regular functions are locally sections. -/
theorem exists_complexVariety_analyticPoints (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    ∃ Y : ComplexVariety (analyticPoints X),
      (∀ T, IsOpen[Y.regular.1] T ↔ ∃ U : X.left.Opens, pointsIn U = T) ∧
      ∀ z x, Y.IsRegularAt z x ↔ ∃ (U : X.left.Opens) (s : Γ(X.left, U)), x ∈ pointsIn U ∧
        ∀ (y : analyticPoints X) (hy : y ∈ pointsIn U), z y = evalHom y hy s :=
  ⟨.ofScheme X, fun _ => isOpen_ofScheme_iff, fun _ _ => isRegularAt_ofScheme⟩

/-- Morphisms of schemes are regular maps of the complex points. -/
theorem isRegularMap_analyticPoints {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] :
    (ComplexVariety.ofScheme X).IsRegularMap (.ofScheme Y)
      fun x => (FurtherTheory.AnalyticPoints.map f x : OnePoint (analyticPoints Y)) := by
  refine (ComplexVariety.ofScheme Y).isRegularMap_iff.2 fun x y hy z hz =>
    isRegularAt_ofScheme.2 ?_
  obtain rfl := OnePoint.coe_injective hy
  obtain ⟨U, s, hU, hs⟩ := isRegularAt_ofScheme.1 hz
  exact ⟨f.left ⁻¹ᵁ U, f.left.app U s, hU, fun x hx =>
    (hs _ hx).trans (FurtherTheory.AnalyticPoints.evalHom_map f x hx s)⟩

end Scheme

/-! ## The punctured line -/

/-- The inverse of the coordinate is regular on the punctured line. -/
theorem isRegularAt_inv_coordinate (x : {z : ℂ // z ≠ 0}) :
    puncturedLine.IsRegularAt (fun z => (z : ℂ)⁻¹) x :=
  ComplexVariety.isRegularAt_puncturedLine.2
    ⟨1, .X, by simpa using x.2, fun y => by simpa using mul_inv_cancel₀ y.2⟩

/-- The exponential function is holomorphic and not regular on the punctured line. -/
theorem not_isRegularAt_exp (x : {z : ℂ // z ≠ 0}) :
    ¬ puncturedLine.IsRegularAt (fun z => Complex.exp z) x := by
  intro h
  obtain ⟨P, Q, hQ, h⟩ := ComplexVariety.isRegularAt_puncturedLine.1 h
  replace h (y : ℂ) (hy : y ≠ 0) : Q.eval y * Complex.exp y = P.eval y := h ⟨y, hy⟩
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := range fun n : ℕ =>
      ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) ?_
        (infinite_range_of_injective fun m n hmn => ?_))
    · rintro _ ⟨n, rfl⟩
      have h0 : ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) Complex.two_pi_I_ne_zero
      have := h _ h0
      rw [Complex.exp_nat_mul_two_pi_mul_I, mul_one] at this
      exact this.symm
    · have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hmn
      exact Nat.succ_injective (Nat.cast_injective this)
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (s := range fun n : ℕ =>
      ((n + 1 : ℕ) : ℂ)) ?_ (infinite_range_of_injective fun m n hmn => ?_))
    · rintro _ ⟨n, rfl⟩
      have := h _ (Nat.cast_ne_zero.2 n.succ_ne_zero)
      rw [hPQ] at this
      by_contra h0
      have h1 := mul_left_cancel₀ h0 (this.trans (mul_one _).symm)
      have h2 : Real.exp ((n + 1 : ℕ) : ℝ) = 1 := Complex.ofReal_injective <| by
        rw [Complex.ofReal_exp, Complex.ofReal_natCast, Complex.ofReal_one, h1]
      exact n.succ_ne_zero (Nat.cast_eq_zero.1 (Real.exp_eq_one_iff _ |>.1 h2))
    · exact Nat.succ_injective (Nat.cast_injective hmn)
  exact hQ (by rw [hQ0, Polynomial.eval_zero])

/-- A polynomial in one variable as a polynomial in the coordinate of the line. -/
theorem eval_aeval_X (v : Fin 1 → ℂ) (P : Polynomial ℂ) :
    eval v (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℂ) P) = P.eval (v 0) := by
  rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply, aeval_X,
    Polynomial.coe_aeval_eq_eval]

/-- The line has a regular map to the one-point compactification of the punctured line that sends
the origin to infinity. -/
theorem isRegularMap_line (hL : AffineVariety.IsAlgebraicSet (univ : Set (Fin 1 → ℂ)))
    {ε : ↥(univ : Set (Fin 1 → ℂ)) → OnePoint {z : ℂ // z ≠ 0}}
    (h0 : ε ⟨0, trivial⟩ = OnePoint.infty)
    (hε : ∀ z : {z : ℂ // z ≠ 0}, ε ⟨fun _ => z, trivial⟩ = z) :
    (affine hL).IsRegularMap puncturedLine ε := by
  refine puncturedLine.isRegularMap_iff.2 fun v x hvx z hz => ?_
  obtain ⟨P, Q, hQ, h⟩ := ComplexVariety.isRegularAt_puncturedLine.1 hz
  have key (v : ↥(univ : Set (Fin 1 → ℂ))) : v.1 0 = 0 ∧ ε v = OnePoint.infty ∨
      ∃ y : {z : ℂ // z ≠ 0}, v.1 0 = y ∧ ε v = y := by
    by_cases hv : v.1 0 = 0
    · refine Or.inl ⟨hv, ?_⟩
      rw [← h0]
      exact congrArg ε (Subtype.ext (funext fun i => Subsingleton.elim 0 i ▸ hv))
    · refine Or.inr ⟨⟨_, hv⟩, rfl, ?_⟩
      rw [← hε]
      exact congrArg ε (Subtype.ext (funext fun i => congrArg v.1 (Subsingleton.elim i 0)))
  refine (ComplexVariety.isRegularAt_affine hL).2
    ⟨X 0 * Polynomial.aeval (X 0) P, X 0 * Polynomial.aeval (X 0) Q, ?_, fun v => ?_⟩
  · obtain ⟨-, hv⟩ | ⟨y, hy, hv⟩ := key v
    · exact absurd (hv.symm.trans hvx) (OnePoint.infty_ne_coe x)
    · obtain rfl := OnePoint.coe_injective (hv.symm.trans hvx)
      rw [map_mul, eval_X, eval_aeval_X, hy]
      exact mul_ne_zero y.2 hQ
  · rw [map_mul, map_mul, eval_X, eval_aeval_X, eval_aeval_X]
    obtain ⟨hv, -⟩ | ⟨y, hy, hv⟩ := key v
    · simp [hv]
    · rw [Function.comp_apply, hv, hy, mul_assoc, h]

/-! ## Regular functions -/

variable {M : Type} [TopologicalSpace M] (X : ComplexVariety M) {z w : M → ℂ} {x : M}

/-- Each point lies in an affine chart, where the regular functions are quotients of polynomials. -/
theorem exists_isRegularChart (x : M) :
    ∃ (U : Set M) (n : ℕ) (f : M → Fin n → ℂ), x ∈ U ∧ IsRegularChart X.IsRegularAt U f :=
  ComplexVariety.exists_isRegularChart_of_cover X.exists_regularCover x

/-- Regular functions are continuous. -/
theorem continuousAt_of_isRegularAt (h : X.IsRegularAt z x) : ContinuousAt z x := by
  obtain ⟨U, n, f, hx, hU, hf, -, hR⟩ := exists_isRegularChart X x
  obtain ⟨P, Q, hQ, hz⟩ := (hR x hx z).1 h
  have hf' : ContinuousAt f x :=
    (continuousOn_iff_continuous_domRestrict.2 hf.continuous).continuousAt (hU.mem_nhds hx)
  have hc (R : MvPolynomial (Fin n) ℂ) : ContinuousAt (fun y => eval (f y) R) x :=
    (MvPolynomial.continuous_eval R).continuousAt.comp hf'
  refine ((hc P).div₀ (hc Q) hQ).congr ?_
  filter_upwards [hU.mem_nhds hx, (hc Q).eventually_ne hQ] with y hy hy'
  rw [← hz y hy, mul_div_cancel_left₀ _ hy']

/-- A function that is regular on a Zariski open set is continuous in the classical topology. -/
theorem continuous_of_pred (T : @TopologicalSpace.Opens M X.regular.1) {z : T → ℂ}
    (h : X.regular.2.pred z) : Continuous z := by
  obtain ⟨z, rfl⟩ : ∃ w : M → ℂ, (fun y : T => w y) = z :=
    ⟨Function.extend Subtype.val z 0, funext fun y => Subtype.val_injective.extend_apply z 0 y⟩
  exact continuous_iff_continuousAt.2 fun x =>
    (continuousAt_of_isRegularAt X ⟨T, x.2, h⟩).comp continuousAt_subtype_val

/-- Constants are regular. -/
theorem isRegularAt_const (c : ℂ) : X.IsRegularAt (fun _ => c) x := by
  obtain ⟨U, n, f, hx, -, -, -, hR⟩ := exists_isRegularChart X x
  exact (hR x hx _).2 ⟨C c, 1, by simp, by simp⟩

/-- Sums of regular functions are regular. -/
theorem isRegularAt_add (hz : X.IsRegularAt z x) (hw : X.IsRegularAt w x) :
    X.IsRegularAt (z + w) x := by
  obtain ⟨U, n, f, hx, -, -, -, hR⟩ := exists_isRegularChart X x
  obtain ⟨P, Q, hQ, hz⟩ := (hR x hx z).1 hz
  obtain ⟨P', Q', hQ', hw⟩ := (hR x hx w).1 hw
  refine (hR x hx _).2 ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], fun y hy => ?_⟩
  simp only [map_mul, map_add, Pi.add_apply, ← hz y hy, ← hw y hy]
  ring

/-- Products of regular functions are regular. -/
theorem isRegularAt_mul (hz : X.IsRegularAt z x) (hw : X.IsRegularAt w x) :
    X.IsRegularAt (z * w) x := by
  obtain ⟨U, n, f, hx, -, -, -, hR⟩ := exists_isRegularChart X x
  obtain ⟨P, Q, hQ, hz⟩ := (hR x hx z).1 hz
  obtain ⟨P', Q', hQ', hw⟩ := (hR x hx w).1 hw
  refine (hR x hx _).2 ⟨P * P', Q * Q', by simp [hQ, hQ'], fun y hy => ?_⟩
  simp only [map_mul, Pi.mul_apply, ← hz y hy, ← hw y hy]
  ring

/-- The inverse of a regular function is regular where it is not zero. -/
theorem isRegularAt_inv (hz : X.IsRegularAt z x) (h0 : z x ≠ 0) : X.IsRegularAt z⁻¹ x := by
  obtain ⟨U, n, f, hx, -, -, -, hR⟩ := exists_isRegularChart X x
  obtain ⟨P, Q, hQ, hz⟩ := (hR x hx z).1 hz
  have hP : eval (f x) P ≠ 0 := by rw [← hz x hx]; exact mul_ne_zero hQ h0
  refine (hR x hx _).2 ⟨P * Q, P * P, by simp [hP], fun y hy => ?_⟩
  simp only [map_mul, Pi.inv_apply, ← hz y hy]
  by_cases h : z y = 0
  · simp [h]
  · field_simp

/-- A function that is regular at a point is regular near it. -/
theorem eventually_isRegularAt (hz : X.IsRegularAt z x) : ∀ᶠ y in 𝓝 x, X.IsRegularAt z y := by
  obtain ⟨U, n, f, hx, hU, hf, -, hR⟩ := exists_isRegularChart X x
  obtain ⟨P, Q, hQ, hz⟩ := (hR x hx z).1 hz
  have hf' : ContinuousAt f x :=
    (continuousOn_iff_continuous_domRestrict.2 hf.continuous).continuousAt (hU.mem_nhds hx)
  filter_upwards [hU.mem_nhds hx,
    ((MvPolynomial.continuous_eval Q).continuousAt.comp hf').eventually_ne hQ] with y hy hy'
  exact (hR y hy z).2 ⟨P, Q, hy', hz⟩

/-- A set that is open in the Zariski topology is open in the classical topology. -/
theorem isOpen_of_isOpen {T : Set M} (hT : IsOpen[X.regular.1] T) : IsOpen T := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h := continuousAt_of_isRegularAt X ((X.isGerms.isOpen_iff T).1 hT x hx)
  have h1 : T.indicator (1 : M → ℂ) x ≠ 0 := by simp [indicator_of_mem hx]
  filter_upwards [h.eventually_ne h1] with y hy using mem_of_indicator_ne_zero hy

/-- Two points of a variety are told apart by a function that is regular at one of them. -/
theorem exists_isRegularAt_ne {x y : M} (hxy : x ≠ y) :
    ∃ z : M → ℂ, X.IsRegularAt z y ∧ z y ≠ 0 ∧ z x = 0 := by
  classical
  obtain ⟨U, n, f, hyU, hU⟩ := exists_isRegularChart X y
  by_cases hx : x ∈ U
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 fun h => hxy (hU.injOn hx hyU h)
    exact ⟨fun t => f t k - f x k, (hU.2.2.2 y hyU _).2 ⟨.X k - C (f x k), 1, by simp, by simp⟩,
      sub_ne_zero.2 hk.symm, sub_self _⟩
  · exact ⟨U.indicator 1, (hU.2.2.2 y hyU _).2 ⟨1, 1, by simp, fun t ht => by simp [ht]⟩,
      by simp [hyU], by simp [hx]⟩

/-- Regular maps are continuous in the classical topology. -/
theorem continuous_of_isRegularMap {N : Type} [TopologicalSpace N] (Y : ComplexVariety N)
    {ε : N → M} (h : Y.IsRegularMap X fun y => (ε y : OnePoint M)) : Continuous ε := by
  rw [X.isRegularMap_iff] at h
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨U, n, f, hy, hU⟩ := exists_isRegularChart X (ε y)
  have hc (z : M → ℂ) (hz : X.IsRegularAt z (ε y)) : ContinuousAt (z ∘ ε) y :=
    continuousAt_of_isRegularAt Y (h y _ rfl (fun t => t.elim 0 z) hz)
  have hyU : ∀ᶠ y' in 𝓝 y, ε y' ∈ U := by
    have h1 := hc (U.indicator 1) ((hU.2.2.2 _ hy _).2 ⟨1, 1, by simp, fun t ht => by simp [ht]⟩)
    filter_upwards [h1.eventually_ne (y := 0) (by simp [hy])] with y' hy'
    exact mem_of_indicator_ne_zero hy'
  have hf : ContinuousAt (fun y' => f (ε y')) y := continuousAt_pi.2 fun k =>
    hc (fun t => f t k) ((hU.2.2.2 _ hy _).2 ⟨.X k, 1, by simp, by simp⟩)
  refine fun W hW => ?_
  obtain ⟨A, hA, hAW⟩ := (hU.2.1.isInducing.nhds_eq_comap ⟨ε y, hy⟩).ge
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hW)
  show ε ⁻¹' W ∈ 𝓝 y
  filter_upwards [hyU, hf.preimage_mem_nhds hA] with y' h1 h2 using hAW (a := ⟨ε y', h1⟩) h2

/-- The points of a variety are Zariski closed. -/
theorem isClosed_point (x : M) : IsClosed[X.regular.1] {x} := by
  refine @IsClosed.mk M X.regular.1 _ ((X.isGerms.isOpen_iff _).2 fun y hy => ?_)
  obtain ⟨z, hz, hzy, hzx⟩ := exists_isRegularAt_ne X (Ne.symm hy)
  have h : X.IsRegularAt ({t | z t ≠ 0}.indicator 1) y := by
    convert isRegularAt_mul X hz (isRegularAt_inv X hz hzy) using 1
    ext t
    by_cases ht : z t = 0 <;> simp [ht]
  refine isRegular_congr (exists_isRegularChart X) hzy h (fun t ht => ?_) (isRegularAt_const X 1)
  rw [indicator_of_mem (by rintro rfl; exact ht hzx), Pi.one_apply]

/-- The classical topology of a variety is Hausdorff. -/
theorem t2Space (X : ComplexVariety M) : T2Space M := X.t2Space

/-- Affine charts cover the line with two origins. -/
theorem exists_cover_doubledLine :
    ∃ (O : SpaceWithFunctions DoubledLine) (C : Set (Set DoubledLine)), C.Finite ∧ ⋃₀ C = univ ∧
      ∀ U ∈ C, ∃ (n : ℕ) (f : DoubledLine → Fin n → ℂ), IsAffineChart O U f := by
  have h (x : DoubledLine) : ∃ (U : Set DoubledLine) (n : ℕ) (f : DoubledLine → Fin n → ℂ), x ∈ U ∧
      IsRegularChart DoubledLine.IsQuotientAt U f := by
    obtain ⟨b, hb⟩ := DoubledLine.exists_line x
    exact ⟨range (DoubledLine.line b), 1, _, ⟨_, hb⟩, DoubledLine.isRegularChart b⟩
  refine ⟨⟨regularTopology _ h, regularSheaf _ h⟩, range fun b => range (DoubledLine.line b),
    finite_range _, eq_univ_of_forall fun x => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := DoubledLine.exists_line x
    exact ⟨_, ⟨b, rfl⟩, _, hb⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨1, _, (DoubledLine.isRegularChart b).isAffineChart (isGerms_regularSheaf _ h)⟩

/-- The line with two origins is no variety. -/
theorem isEmpty_doubledLine : IsEmpty (ComplexVariety DoubledLine) :=
  ⟨fun X => DoubledLine.not_t2Space X.t2Space⟩

/-- An algebraic set is closed. -/
theorem isClosed_of_isAlgebraicSet {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : AffineVariety.IsAlgebraicSet V) : IsClosed V := by
  obtain ⟨S, rfl⟩ := hV
  simp only [ofPred_forall]
  exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

include X in
/-- A variety is locally compact. -/
theorem locallyCompactSpace : LocallyCompactSpace M := by
  have := X.t2Space
  have : WeaklyLocallyCompactSpace M := ⟨fun x => by
    obtain ⟨U, n, f, hx, hU, hf, hV, -⟩ := exists_isRegularChart X x
    have hc : IsClosedEmbedding (U.domRestrict f) :=
      ⟨hf, by rw [range_domRestrict]; exact isClosed_of_isAlgebraicSet hV⟩
    have := hc.locallyCompactSpace
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
    exact ⟨_, hK.image continuous_subtype_val, hU.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hxK⟩⟩
  infer_instance

include X in
/-- A variety has a countable basis of open sets. -/
theorem secondCountableTopology : SecondCountableTopology M := by
  obtain ⟨C, hC, hC', h⟩ := X.exists_cover
  have := hC.countable.to_subtype
  have (U : C) : SecondCountableTopology U := by
    obtain ⟨n, f, -, hf, -⟩ := h U U.2
    exact hf.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun U : C => (U : Set M))
    (fun U => by obtain ⟨n, f, hU, -⟩ := h U U.2; exact hU) (by rw [← sUnion_eq_iUnion, hC'])

/-- The rational numbers with the topology of the line are no variety. -/
theorem isEmpty_rat : IsEmpty (ComplexVariety ℚ) :=
  ⟨fun X => by
    have := locallyCompactSpace X
    obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed
      (fun q : ℚ => isClosed_singleton (x := q))
      (iUnion_of_singleton ℚ)
    rw [interior_singleton] at hq
    exact hq.ne_empty rfl⟩

/-- An uncountable discrete space is no variety. -/
theorem isEmpty_discrete [DiscreteTopology M] [Uncountable M] : IsEmpty (ComplexVariety M) :=
  ⟨fun X => by
    have := secondCountableTopology X
    exact not_countable (α := M) (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)⟩

end FurtherNotions.ComplexVarietySanity
