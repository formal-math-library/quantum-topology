import Canon.Lemmas.CharacterVariety.GLOneRepresentations
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Involutions in `GL₂` in characteristic `2`

Let `k` be an infinite field of characteristic `2`. The representation scheme of the group of
order two in `GL₂` is the scheme of matrices `1 + N` with `N² = 0`, where `N` has entries
`a, b, c, d`. Two of its `k`-points are compared:

* at the trivial representation the local ring is not regular: `(a + d)² = 0`, and a deformation
  over the dual numbers shows that `a + d` is not zero in the local ring;
* at the unipotent involution `[[1, 1], [0, 1]]` the entry `b` is a unit, so `d = a` and
  `c = a² / b`: the local ring is that of the plane at a point, hence regular.

Both points have the same class in the character variety: the involutions `[[1, t], [0, 1]]` with
`t ≠ 0` are conjugate, and an invariant regular function takes their common value at `t = 0` too.
So a point of the character variety can be the class of a smooth and of a singular point of the
representation scheme at once.
-/

open MvPolynomial

noncomputable section

namespace Matrix.GeneralLinearGroup

section OrderTwo

/-- A homomorphism out of the group of order two is determined by the image of the generator. -/
theorem hom_ext_zmod_two {M : Type*} [Monoid M] {f f' : Multiplicative (ZMod 2) →* M}
    (h : f (Multiplicative.ofAdd 1) = f' (Multiplicative.ofAdd 1)) : f = f' := by
  refine MonoidHom.ext fun γ => ?_
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (Multiplicative.toAdd γ) with h' | h'
  · rw [show γ = 1 from h', map_one, map_one]
  · rw [show γ = Multiplicative.ofAdd 1 from h', h]

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] {G : Subgroup (GL n k)}

/-- Algebra maps out of the representation algebra of the group of order two that agree on the
entries of the matrix of the generator are equal. -/
theorem RepresentationAlgebra.algHom_ext_zmod_two {A : Type*} [Semiring A] [Algebra k A]
    {f f' : RepresentationAlgebra (Multiplicative (ZMod 2)) G →ₐ[k] A}
    (h : ∀ i j, f (universalMatrix (Multiplicative.ofAdd 1) i j) =
      f' (universalMatrix (Multiplicative.ofAdd 1) i j)) : f = f' := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_)
  obtain ⟨γ, i, j⟩ := x
  change f (universalMatrix γ i j) = f' (universalMatrix γ i j)
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (Multiplicative.toAdd γ) with h' | h'
  · rw [show γ = 1 from h', universalMatrix_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, map_one, map_one]
    · rw [Matrix.one_apply_ne hij, map_zero, map_zero]
  · rw [show γ = Multiplicative.ofAdd 1 from h']
    exact h i j

/-- The matrix of the generator of the group of order two squares to `1` in the representation
algebra. -/
theorem RepresentationAlgebra.universalMatrix_generator_mul_self :
    universalMatrix (G := G) (Multiplicative.ofAdd (1 : ZMod 2)) *
      universalMatrix (G := G) (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
  rw [← universalMatrix_mul, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide, ofAdd_zero,
    universalMatrix_one]

end OrderTwo

variable {k : Type*} [Field k] [CharP k 2]

/-- A `k`-algebra has characteristic `2` when `k` does. -/
theorem two_eq_zero_of_algebra (A : Type*) [CommRing A] [Algebra k A] : (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap k A) 2, CharTwo.two_eq_zero, map_zero]

/-- The involution `[[1 + a, b], [c, 1 + a]]` over an algebra of characteristic `2`, with
`b * c = a²`. -/
theorem involution_mul_self {A : Type*} [CommRing A] [Algebra k A] {a b c : A}
    (h : b * c = a * a) :
    !![1 + a, b; c, 1 + a] * !![1 + a, b; c, 1 + a] = 1 := by
  have h2 := two_eq_zero_of_algebra (k := k) A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne]
  · linear_combination h + (a + a * a) * h2
  · linear_combination ((1 + a) * b) * h2
  · linear_combination ((1 + a) * c) * h2
  · linear_combination h + (a + a * a) * h2

/-- The unipotent involution `[[1, t], [0, 1]]` of `GL₂(k)`. -/
def unipotentInvolution (t : k) : GL (Fin 2) k :=
  have h : !![1, t; 0, 1] * !![1, t; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) k) := by
    simpa using involution_mul_self (k := k) (a := (0 : k)) (b := t) (c := 0) (by simp)
  ⟨!![1, t; 0, 1], !![1, t; 0, 1], h, h⟩

/-- The representation of the group of order two in `GL₂(k)` sending the generator to
`[[1, t], [0, 1]]`. -/
def unipotentInvolutionRep (t : k) :
    Multiplicative (ZMod 2) →* (⊤ : Subgroup (GL (Fin 2) k)) :=
  Subgroup.topEquiv.symm.toMonoidHom.comp
    (ofInvolution (unipotentInvolution t) (Units.ext (unipotentInvolution t).mul_inv))

/-- The generator acts in `unipotentInvolutionRep t` by `[[1, t], [0, 1]]`. -/
theorem unipotentInvolutionRep_generator (t : k) :
    ((unipotentInvolutionRep t (Multiplicative.ofAdd 1) : GL (Fin 2) k) :
      Matrix (Fin 2) (Fin 2) k) = !![1, t; 0, 1] := by
  change ((ofInvolution (unipotentInvolution t) (Units.ext (unipotentInvolution t).mul_inv)
    (Multiplicative.ofAdd 1) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = _
  rw [ofInvolution_apply, if_neg (by decide)]
  rfl

/-- For `t = 0` the representation is trivial. -/
theorem unipotentInvolutionRep_zero : unipotentInvolutionRep (0 : k) = 1 :=
  hom_ext_zmod_two (Subtype.ext (Units.ext (by
    rw [unipotentInvolutionRep_generator, MonoidHom.one_apply, OneMemClass.coe_one, Units.val_one,
      Matrix.one_fin_two])))

/-- For `t ≠ 0` the representations `unipotentInvolutionRep t` are conjugate. -/
theorem repConj_unipotentInvolutionRep {t : k} (ht : t ≠ 0) :
    ∃ g : (⊤ : Subgroup (GL (Fin 2) k)),
      repConj g (unipotentInvolutionRep 1) = unipotentInvolutionRep t := by
  have h₁ : !![t, 0; 0, 1] * !![t⁻¹, 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) k) := by
    simp [Matrix.one_fin_two, mul_inv_cancel₀ ht]
  have h₂ : !![t⁻¹, 0; 0, 1] * !![t, 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) k) := by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ ht]
  refine ⟨⟨⟨_, _, h₁, h₂⟩, Subgroup.mem_top _⟩, hom_ext_zmod_two (Subtype.ext ?_)⟩
  rw [repConj_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, unipotentInvolutionRep_generator,
    unipotentInvolutionRep_generator]
  simp

/-- An invariant regular function takes the same value at the trivial representation and at the
unipotent involution: the two have the same class in the character variety. -/
theorem characterVariety.mk_unipotentInvolutionRep_one [Infinite k] :
    characterVariety.ofRep (unipotentInvolutionRep (1 : k)) =
      characterVariety.ofRep (1 : Multiplicative (ZMod 2) →* (⊤ : Subgroup (GL (Fin 2) k))) := by
  refine characterVariety.mk_eq_mk_iff.2 fun f hf => ?_
  obtain ⟨p, hp⟩ : ∃ p : Polynomial k, ∀ t, f (unipotentInvolutionRep t) = p.eval t := by
    refine Algebra.adjoin_induction (p := fun h _ => ∃ p : Polynomial k,
      ∀ t, h (unipotentInvolutionRep t) = p.eval t) ?_ ?_ ?_ ?_ hf.1
    · rintro _ ⟨⟨γ, i, j⟩, rfl⟩
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (Multiplicative.toAdd γ) with h' | h'
      · refine ⟨Polynomial.C ((1 : Matrix (Fin 2) (Fin 2) k) i j), fun t => ?_⟩
        rw [show γ = 1 from h', Polynomial.eval_C]
        change ((unipotentInvolutionRep t 1 : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) i j = _
        rw [map_one]
        rfl
      · refine ⟨!![1, Polynomial.X; 0, 1] i j, fun t => ?_⟩
        rw [show γ = Multiplicative.ofAdd 1 from h']
        change ((unipotentInvolutionRep t (Multiplicative.ofAdd 1) : GL (Fin 2) k) :
          Matrix (Fin 2) (Fin 2) k) i j = _
        rw [unipotentInvolutionRep_generator]
        fin_cases i <;> fin_cases j <;> simp
    · exact fun c => ⟨Polynomial.C c, fun t => Polynomial.eval_C.symm⟩
    · rintro f₁ f₂ _ _ ⟨p₁, h₁⟩ ⟨p₂, h₂⟩
      exact ⟨p₁ + p₂, fun t => by rw [Pi.add_apply, Polynomial.eval_add, h₁, h₂]⟩
    · rintro f₁ f₂ _ _ ⟨p₁, h₁⟩ ⟨p₂, h₂⟩
      exact ⟨p₁ * p₂, fun t => by rw [Pi.mul_apply, Polynomial.eval_mul, h₁, h₂]⟩
  have hconst : p = Polynomial.C (f (unipotentInvolutionRep 1)) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => ?_)
    obtain ⟨g, hg⟩ := repConj_unipotentInvolutionRep (t := t) ht
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C, ← hp, ← hg]
    exact hf.2 g _
  have h0 := hp 0
  rw [unipotentInvolutionRep_zero, hconst, Polynomial.eval_C] at h0
  exact h0.symm

section LocalRings

variable [Infinite k]

/-- The point over `A` of the representation scheme in `GL₂` given by a matrix with square `1`. -/
def involutionPoint {A : Type*} [CommRing A] [Algebra k A] (M : Matrix (Fin 2) (Fin 2) A)
    (hM : M * M = 1) :
    Multiplicative (ZMod 2) →* points (⊤ : Subgroup (GL (Fin 2) k)) A :=
  (topPoints k (Fin 2) A).comp (ofInvolution ⟨M, M, hM, hM⟩ (Units.ext hM))

omit [CharP k 2] in
/-- The classifying map of `involutionPoint M` sends the matrix of the generator to `M`. -/
theorem lift_involutionPoint {A : Type*} [CommRing A] [Algebra k A]
    (M : Matrix (Fin 2) (Fin 2) A) (hM : M * M = 1) (i j : Fin 2) :
    RepresentationAlgebra.lift (involutionPoint (k := k) M hM)
      (RepresentationAlgebra.universalMatrix (Multiplicative.ofAdd 1) i j) = M i j := by
  rw [RepresentationAlgebra.lift_universalMatrix]
  change ((ofInvolution (⟨M, M, hM, hM⟩ : GL (Fin 2) A) (Units.ext hM)
    (Multiplicative.ofAdd 1) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) i j = _
  rw [ofInvolution_apply, if_neg (by decide)]

/-- At the trivial representation the representation scheme of the group of order two in `GL₂` is
not regular: the local ring is not a domain. -/
theorem not_isRegularLocalRing_one_glTwo :
    haveI := RingHom.ker_isPrime (RepresentationAlgebra.lift
      ((toPoints (⊤ : Subgroup (GL (Fin 2) k))).comp
        (1 : Multiplicative (ZMod 2) →* (⊤ : Subgroup (GL (Fin 2) k)))))
    ¬ IsRegularLocalRing (Localization.AtPrime (RingHom.ker (RepresentationAlgebra.lift
      ((toPoints (⊤ : Subgroup (GL (Fin 2) k))).comp
        (1 : Multiplicative (ZMod 2) →* (⊤ : Subgroup (GL (Fin 2) k))))))) := by
  set φ := RepresentationAlgebra.lift ((toPoints (⊤ : Subgroup (GL (Fin 2) k))).comp
    (1 : Multiplicative (ZMod 2) →* (⊤ : Subgroup (GL (Fin 2) k)))) with hφ
  set P := RingHom.ker φ with hP
  have : P.IsPrime := RingHom.ker_isPrime φ
  intro hreg
  have : IsDomain (Localization.AtPrime P) := IsRegularLocalRing.isDomain (Localization.AtPrime P)
  set U := RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
    (Multiplicative.ofAdd (1 : ZMod 2)) with hU
  -- `(a + d)² = 0`
  have hsq : (U 0 0 + U 1 1) * (U 0 0 + U 1 1) = 0 := by
    have h := RepresentationAlgebra.universalMatrix_generator_mul_self
      (G := (⊤ : Subgroup (GL (Fin 2) k)))
    rw [← hU] at h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00 h11
    linear_combination h00 + h11 + (1 + U 0 0 * U 1 1 - U 0 1 * U 1 0) *
      two_eq_zero_of_algebra (k := k)
        (RepresentationAlgebra (Multiplicative (ZMod 2)) (⊤ : Subgroup (GL (Fin 2) k)))
  have hzero : algebraMap _ (Localization.AtPrime P) (U 0 0 + U 1 1) = 0 :=
    mul_self_eq_zero.1 (by rw [← map_mul, hsq, map_zero])
  obtain ⟨s, hs⟩ :=
    (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).1 hzero
  -- a deformation over the dual numbers sees `a + d`
  have heps : (1 + DualNumber.eps : DualNumber k) * (1 + DualNumber.eps) = 1 :=
    (onePlusEps k).mul_inv
  have hM : !![1 + DualNumber.eps, 0; 0, 1] * !![1 + DualNumber.eps, 0; 0, 1] =
      (1 : Matrix (Fin 2) (Fin 2) (DualNumber k)) := by
    simp [Matrix.one_fin_two, heps]
  set ψ := RepresentationAlgebra.lift (involutionPoint (k := k) _ hM) with hψ
  have hfst : (TrivSqZeroExt.fstHom k k k).comp ψ = φ := by
    refine RepresentationAlgebra.algHom_ext_zmod_two fun i j => ?_
    rw [AlgHom.comp_apply, hψ, lift_involutionPoint, hφ,
      RepresentationAlgebra.lift_universalMatrix]
    change _ = (1 : Matrix (Fin 2) (Fin 2) k) i j
    fin_cases i <;> fin_cases j <;> simp
  have h3 := congrArg ψ hs
  rw [map_mul, map_add, hψ, lift_involutionPoint, lift_involutionPoint, map_zero, ← hψ] at h3
  have h4 := congrArg TrivSqZeroExt.snd h3
  have h2 : (1 : k) + 1 = 0 := CharTwo.add_self_eq_zero 1
  simp [h2] at h4
  refine s.2 ?_
  change φ s = 0
  rw [← hfst, AlgHom.comp_apply]
  simpa using h4

/-- At the unipotent involution `[[1, 1], [0, 1]]` the representation scheme of the group of order
two in `GL₂` is regular: its local ring is that of the plane at a point. -/
theorem isRegularLocalRing_unipotentInvolutionRep :
    haveI := RingHom.ker_isPrime (RepresentationAlgebra.lift
      ((toPoints (⊤ : Subgroup (GL (Fin 2) k))).comp (unipotentInvolutionRep 1)))
    IsRegularLocalRing (Localization.AtPrime (RingHom.ker (RepresentationAlgebra.lift
      ((toPoints (⊤ : Subgroup (GL (Fin 2) k))).comp (unipotentInvolutionRep 1))))) := by
  set φ := RepresentationAlgebra.lift
    ((toPoints (⊤ : Subgroup (GL (Fin 2) k))).comp (unipotentInvolutionRep (1 : k))) with hφ
  set P := RingHom.ker φ with hP
  have : P.IsPrime := RingHom.ker_isPrime φ
  set U := RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
    (Multiplicative.ofAdd (1 : ZMod 2)) with hU
  have hφU : ∀ i j, φ (U i j) = !![(1 : k), 1; 0, 1] i j := fun i j => by
    rw [hφ, hU, RepresentationAlgebra.lift_universalMatrix, ← unipotentInvolutionRep_generator]
    rfl
  -- the point `(0, 1)` of the plane
  set e : MvPolynomial (Fin 2) k →ₐ[k] k := aeval ![0, 1] with he
  set Q := RingHom.ker e with hQ
  have : Q.IsPrime := RingHom.ker_isPrime e
  set eT : Localization.AtPrime Q →ₐ[k] k := IsLocalization.liftAlgHom (M := Q.primeCompl)
    (f := e) fun y => IsUnit.mk0 _ y.2 with heT
  have heT_map : ∀ p, eT (algebraMap _ (Localization.AtPrime Q) p) = e p := fun p => by
    rw [heT]
    exact IsLocalization.lift_eq _ _
  have hmax : RingHom.ker eT = IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
    IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective eT fun c =>
        ⟨algebraMap k (Localization.AtPrime Q) c, eT.commutes c⟩)
  set α : Localization.AtPrime Q :=
    algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime Q) (X 0)
  set β : Localization.AtPrime Q :=
    algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime Q) (X 1)
  have hβ : IsUnit β := IsLocalization.map_units (Localization.AtPrime Q) (⟨X 1, by
    change e (X 1) ≠ 0
    simp [he]⟩ : Q.primeCompl)
  obtain ⟨u, hu⟩ := hβ
  have hM := involution_mul_self (k := k) (a := α) (b := β) (c := ↑u⁻¹ * (α * α))
    (by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul])
  set F := RepresentationAlgebra.lift (involutionPoint (k := k) _ hM) with hF
  have hFU : ∀ i j, F (U i j) = !![1 + α, β; ↑u⁻¹ * (α * α), 1 + α] i j :=
    lift_involutionPoint _ hM
  have hα : eT α = 0 := (heT_map _).trans (by simp [he])
  have hβ1 : eT β = 1 := (heT_map _).trans (by simp [he])
  have heF : eT.comp F = φ := by
    refine RepresentationAlgebra.algHom_ext_zmod_two fun i j => ?_
    rw [AlgHom.comp_apply, ← hU, hFU, hφU]
    fin_cases i <;> fin_cases j <;> simp [hα, hβ1]
  have hFs : ∀ y : P.primeCompl, IsUnit (F y) := fun y => by
    refine IsLocalRing.notMem_maximalIdeal.1 fun hy => y.2 ?_
    rw [← hmax, RingHom.mem_ker, ← AlgHom.comp_apply, heF] at hy
    exact hy
  set F₁ : Localization.AtPrime P →ₐ[k] Localization.AtPrime Q :=
    IsLocalization.liftAlgHom (M := P.primeCompl) (f := F) hFs with hF₁
  -- the inverse map reads off the entries `a` and `b`
  set H : MvPolynomial (Fin 2) k →ₐ[k] RepresentationAlgebra (Multiplicative (ZMod 2))
    (⊤ : Subgroup (GL (Fin 2) k)) := aeval ![U 0 0 - 1, U 0 1] with hH
  have hφH : φ.comp H = e := MvPolynomial.algHom_ext fun i => by
    fin_cases i <;> simp [hH, he, hφU]
  have hHs : ∀ y : Q.primeCompl,
      IsUnit (((IsScalarTower.toAlgHom k _ (Localization.AtPrime P)).comp H) y) := fun y => by
    refine IsLocalization.map_units (Localization.AtPrime P)
      (⟨H y, fun hy => y.2 ?_⟩ : P.primeCompl)
    change e y = 0
    rw [← hφH]
    exact hy
  set H₁ : Localization.AtPrime Q →ₐ[k] Localization.AtPrime P :=
    IsLocalization.liftAlgHom (M := Q.primeCompl)
    (f := (IsScalarTower.toAlgHom k _ (Localization.AtPrime P)).comp H) hHs with hH₁
  have hF₁_map : ∀ x, F₁ (algebraMap _ (Localization.AtPrime P) x) = F x := fun x => by
    rw [hF₁]
    exact IsLocalization.lift_eq _ _
  have hH₁_map : ∀ p, H₁ (algebraMap _ (Localization.AtPrime Q) p) =
      algebraMap _ (Localization.AtPrime P) (H p) := fun p => by
    rw [hH₁]
    exact IsLocalization.lift_eq _ _
  have hH₁α : H₁ α = algebraMap _ (Localization.AtPrime P) (U 0 0 - 1) :=
    (hH₁_map _).trans (congrArg _ (by simp [hH]))
  have hH₁α' : H₁ (1 + α) = algebraMap _ (Localization.AtPrime P) (U 0 0) := by
    rw [← map_one (algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime Q)), ← map_add,
      hH₁_map]
    exact congrArg _ (by simp [hH])
  have hH₁β : H₁ β = algebraMap _ (Localization.AtPrime P) (U 0 1) :=
    (hH₁_map _).trans (by simp [hH])
  have hb : IsUnit (algebraMap _ (Localization.AtPrime P) (U 0 1)) :=
    IsLocalization.map_units (Localization.AtPrime P)
      (⟨U 0 1, by change φ (U 0 1) ≠ 0; simp [hφU]⟩ : P.primeCompl)
  have hUU := RepresentationAlgebra.universalMatrix_generator_mul_self
    (G := (⊤ : Subgroup (GL (Fin 2) k)))
  rw [← hU] at hUU
  have h00 := congrFun (congrFun hUU 0) 0
  have h01 := congrFun (congrFun hUU 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne] at h00 h01
  have h2 := two_eq_zero_of_algebra (k := k)
    (RepresentationAlgebra (Multiplicative (ZMod 2)) (⊤ : Subgroup (GL (Fin 2) k)))
  have hb11 : U 0 1 * U 1 1 = U 0 1 * U 0 0 := by
    linear_combination h01 - U 0 0 * U 0 1 * h2
  have hd : algebraMap _ (Localization.AtPrime P) (U 1 1) =
      algebraMap _ (Localization.AtPrime P) (U 0 0) :=
    hb.mul_left_cancel (by rw [← map_mul, ← map_mul, hb11])
  have hHF : (H₁.comp F) = IsScalarTower.toAlgHom k _ (Localization.AtPrime P) := by
    refine RepresentationAlgebra.algHom_ext_zmod_two fun i j => ?_
    rw [AlgHom.comp_apply, ← hU, hFU]
    fin_cases i <;> fin_cases j
    · exact hH₁α'
    · exact hH₁β
    · refine hb.mul_left_cancel ?_
      change _ * H₁ (↑u⁻¹ * (α * α)) = _
      rw [← hH₁β, ← map_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul, map_mul, hH₁α, hu, hH₁β,
        IsScalarTower.toAlgHom_apply, ← map_mul, ← map_mul]
      refine congrArg _ ?_
      change _ = U 0 1 * U 1 0
      linear_combination h00 + (1 - U 0 0 - U 0 1 * U 1 0) * h2
    · exact hH₁α'.trans hd.symm
  have hid₁ : H₁.comp F₁ = AlgHom.id k (Localization.AtPrime P) := by
    refine IsLocalization.algHom_ext P.primeCompl ?_
    refine AlgHom.ext fun x => ?_
    change H₁ (F₁ (algebraMap _ _ x)) = algebraMap _ _ x
    rw [hF₁_map]
    exact DFunLike.congr_fun hHF x
  have hid₂ : F₁.comp H₁ = AlgHom.id k (Localization.AtPrime Q) := by
    refine IsLocalization.algHom_ext Q.primeCompl ?_
    refine MvPolynomial.algHom_ext fun i => ?_
    change F₁ (H₁ (algebraMap _ _ (X i))) = algebraMap _ _ (X i)
    rw [hH₁_map, hF₁_map]
    fin_cases i <;> simp [hH, hFU, α, β]
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularRing.isRegularLocalRing_localization Q
  exact IsRegularLocalRing.of_ringEquiv (AlgEquiv.ofAlgHom F₁ H₁ hid₂ hid₁).symm.toRingEquiv

end LocalRings

end Matrix.GeneralLinearGroup
