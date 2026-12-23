import Canon.ClassicalLanglands.DModule.Bidifferential
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for bidifferential operators

Fixing one argument of a bidifferential operator gives a differential operator, and
`P ↦ ((a, b) ↦ a P b)` embeds the differential operators.  Multiplication is balanced over the
functions and turns a derivation into the sum of its two actions.  On the affine line
`(a, b) ↦ a' b` is bidifferential and takes `(x, 1)` to `1` and `(1, x)` to `0`; on the point
`Spec ℂ` over `ℝ` the map `(a, b) ↦ ā b` is not bidifferential.
-/

namespace ClassicalLanglands.BidifferentialTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.DifferentialOperatorSheafTests
  TopologicalSpace Opposite TensorProduct

attribute [local instance] sectionsAlgebra

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- Fixing the first argument gives a differential operator. -/
def fixFirst (Φ : Bidifferential X U) (a : Γ(X.left, U)) : differentialOperatorsOn X U :=
  ⟨fun V => Φ.1 V (restrictSections X V.2 a),
    fun V W h b => by rw [Φ.2.1 V W h, restrictSections_restrictSections],
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := Φ.2.2 x hx
      exact ⟨W, hW, n, fun V hV => (hn V hV _).1⟩⟩

/-- Fixing the second argument gives a differential operator. -/
def fixSecond (Φ : Bidifferential X U) (b : Γ(X.left, U)) : differentialOperatorsOn X U :=
  ⟨fun V => (Φ.1 V).flip (restrictSections X V.2 b),
    fun V W h a => by
      change restrictSections X h (Φ.1 V a (restrictSections X V.2 b)) = _
      rw [Φ.2.1 V W h, restrictSections_restrictSections]
      rfl,
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := Φ.2.2 x hx
      exact ⟨W, hW, n, fun V hV => (hn V hV _).2⟩⟩

/-- The operator `(a, b) ↦ a P b`. -/
def actSecond (P : differentialOperatorsOn X U) : Bidifferential X U :=
  bidifferentialPrecomp U ((1 : differentialOperatorsOn X U) ⊗ₜ[k] P) (bidifferentialMul X U)

theorem actSecond_apply (P : differentialOperatorsOn X U) (V : {V : X.left.Opens // V ≤ U})
    (a b : Γ(X.left, V.1)) : (actSecond P).1 V a b = a * P.1 V b :=
  (bidifferentialPrecomp_tmul_apply 1 P _ V a b).trans (bidifferentialMul_apply V _ _)

/-- At first argument one, `(a, b) ↦ a P b` is `P`. -/
theorem fixFirst_actSecond (P : differentialOperatorsOn X U) :
    fixFirst (actSecond P) 1 = P := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun b => ?_)
  change (actSecond P).1 V (restrictSections X V.2 1) b = _
  rw [actSecond_apply, map_one, one_mul]

/-- The differential operators embed in the bidifferential ones. -/
theorem actSecond_injective : Function.Injective (actSecond (X := X) (U := U)) :=
  Function.LeftInverse.injective (g := fun Φ => fixFirst Φ 1) fixFirst_actSecond

/-- Fixing an argument of multiplication by functions gives multiplication. -/
theorem fix_mul (a : Γ(X.left, U)) :
    fixFirst (bidifferentialMul X U) a = mulOn X U a ∧
      fixSecond (bidifferentialMul X U) a = mulOn X U a :=
  ⟨Subtype.ext (funext fun _ => LinearMap.ext fun _ => rfl),
    Subtype.ext (funext fun _ => LinearMap.ext fun _ => mul_comm _ _)⟩

/-- Multiplication is balanced: a function acts alike in either argument and after. -/
theorem mul_balanced (a : Γ(X.left, U)) :
    bidifferentialPrecomp U (mulOn X U a ⊗ₜ[k] 1) (bidifferentialMul X U) =
        bidifferentialPostcomp (mulOn X U a) (bidifferentialMul X U) ∧
      bidifferentialPrecomp U ((1 : differentialOperatorsOn X U) ⊗ₜ[k] mulOn X U a)
          (bidifferentialMul X U) =
        bidifferentialPostcomp (mulOn X U a) (bidifferentialMul X U) := by
  constructor <;> refine Bidifferential.ext fun V b c => ?_
  · rw [bidifferentialPrecomp_tmul_apply]
    exact mul_assoc (restrictSections X V.2 a) b c
  · rw [bidifferentialPrecomp_tmul_apply]
    exact mul_left_comm b (restrictSections X V.2 a) c

/-- A derivation after multiplication is the sum of the derivation in each argument. -/
theorem postcomp_mul_eq_add (v : differentialOperatorsOn X U)
    (hv : ∀ (V : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, V.1)),
      v.1 V (a * b) = a * v.1 V b + b * v.1 V a) :
    bidifferentialPostcomp v (bidifferentialMul X U) =
      bidifferentialPrecomp U (v ⊗ₜ[k] 1) (bidifferentialMul X U) +
        bidifferentialPrecomp U ((1 : differentialOperatorsOn X U) ⊗ₜ[k] v)
          (bidifferentialMul X U) := by
  refine Bidifferential.ext fun V a b => ?_
  refine (hv V a b).trans ?_
  change _ = (bidifferentialPrecomp U (v ⊗ₜ[k] 1) (bidifferentialMul X U)).1 V a b +
    (actSecond v).1 V a b
  rw [actSecond_apply, bidifferentialPrecomp_tmul_apply]
  exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))

/-- A bidifferential operator which is zero near every point is zero. -/
theorem eq_zero_of_locally_zero (Φ : Bidifferential X U)
    (h : ∀ x ∈ U, ∃ (W : X.left.Opens) (hW : W ≤ U), x ∈ W ∧ restrictBidifferential hW Φ = 0) :
    Φ = 0 := by
  refine Bidifferential.ext fun V a b => TopCat.Presheaf.IsSheaf.section_ext X.left.sheaf.2
    fun x hx => ?_
  obtain ⟨W, hW, hxW, e⟩ := h x (V.2 hx)
  refine ⟨V.1 ⊓ W, inf_le_left, ⟨hx, hxW⟩, ?_⟩
  refine (Φ.2.1 V ⟨V.1 ⊓ W, inf_le_left.trans V.2⟩ inf_le_left a b).trans ?_
  refine Eq.trans ?_ (map_zero (restrictSections X (inf_le_left : V.1 ⊓ W ≤ V.1))).symm
  exact congrArg (fun Ψ : Bidifferential X W => Ψ.1 ⟨V.1 ⊓ W, inf_le_right⟩
    (restrictSections X inf_le_left a) (restrictSections X inf_le_left b)) e

end General

section Line

variable (k : Type u) [Field k]

/-- The coordinate of the affine line. -/
def coord : Γ((specOver k (Polynomial k)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X

/-- The derivative on the affine line. -/
def derivative : differentialOperatorsOn (specOver k (Polynomial k)) ⊤ :=
  derivationOperator Polynomial.derivative'

/-- The derivative obeys the Leibniz rule. -/
theorem derivative_mul (V : {V : (specOver k (Polynomial k)).left.Opens // V ≤ ⊤})
    (a b : Γ((specOver k (Polynomial k)).left, V.1)) :
    (derivative k).1 V (a * b) = a * (derivative k).1 V b + b * (derivative k).1 V a :=
  germ_injective fun y => localDerivation_mul Polynomial.derivative' (germ a y) (germ b y)

theorem derivative_coord : (derivative k).1 ⟨⊤, le_rfl⟩ (coord k) = 1 :=
  (derivationOperator_apply (k := k) (A := Polynomial k) Polynomial.derivative'
    Polynomial.X).trans (by simp)

theorem derivative_one : (derivative k).1 ⟨⊤, le_rfl⟩ 1 = 0 := by
  have h := derivative_mul k ⟨⊤, le_rfl⟩ 1 1
  rw [one_mul, one_mul] at h
  exact left_eq_add.1 h

theorem nontrivial_line : Nontrivial Γ((specOver k (Polynomial k)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).commRingCatIsoToRingEquiv.surjective.nontrivial

/-- `(a, b) ↦ a' b` takes `(x, 1)` to one and `(1, x)` to zero, and `(a, b) ↦ a b'` the other
way round. -/
theorem first_second_values :
    let T := bidifferentialPrecomp (X := specOver k (Polynomial k)) ⊤
    ((T (derivative k ⊗ₜ[k] 1)) (bidifferentialMul _ ⊤)).1 ⟨⊤, le_rfl⟩ (coord k) 1 = 1 ∧
      ((T (derivative k ⊗ₜ[k] 1)) (bidifferentialMul _ ⊤)).1 ⟨⊤, le_rfl⟩ 1 (coord k) = 0 ∧
      ((T (1 ⊗ₜ[k] derivative k)) (bidifferentialMul _ ⊤)).1 ⟨⊤, le_rfl⟩ 1 (coord k) = 1 := by
  refine ⟨(bidifferentialPrecomp_tmul_apply _ _ _ _ _ _).trans ?_,
    (bidifferentialPrecomp_tmul_apply _ _ _ _ _ _).trans ?_,
    (bidifferentialPrecomp_tmul_apply _ _ _ _ _ _).trans ?_⟩
  · exact (congrArg (· * 1) (derivative_coord k)).trans (mul_one 1)
  · exact (congrArg (· * _) (derivative_one k)).trans (zero_mul _)
  · exact (congrArg (1 * ·) (derivative_coord k)).trans (mul_one 1)

/-- The two first order operators differ. -/
theorem first_ne_second :
    bidifferentialPrecomp (X := specOver k (Polynomial k)) ⊤ (derivative k ⊗ₜ[k] 1)
        (bidifferentialMul _ ⊤) ≠
      bidifferentialPrecomp ⊤ (1 ⊗ₜ[k] derivative k) (bidifferentialMul _ ⊤) := fun h => by
  obtain ⟨-, h0, h1⟩ := first_second_values k
  have := nontrivial_line k
  exact zero_ne_one ((h0.symm.trans (congrArg (fun Φ : Bidifferential _ _ =>
    Φ.1 ⟨⊤, le_rfl⟩ 1 (coord k)) h)).trans h1)

/-- The derivative after multiplication is the sum of its two actions. -/
theorem derivative_mul_eq_add :
    bidifferentialPostcomp (derivative k) (bidifferentialMul _ ⊤) =
      bidifferentialPrecomp ⊤ (derivative k ⊗ₜ[k] 1) (bidifferentialMul _ ⊤) +
        bidifferentialPrecomp ⊤ (1 ⊗ₜ[k] derivative k) (bidifferentialMul _ ⊤) :=
  postcomp_mul_eq_add (derivative k) (derivative_mul k)

/-- An operator in the first factor acts in the first argument: some operator with `v x = 1` and
`v 1 = 0` gives an operator with value one at `(x, 1)`. -/
theorem exists_first_value : ∃ (X : Over (Spec (CommRingCat.of k)))
    (v : differentialOperatorsOn X ⊤) (x : Γ(X.left, ⊤)), Nontrivial Γ(X.left, ⊤) ∧
      v.1 ⟨⊤, le_rfl⟩ x = 1 ∧ v.1 ⟨⊤, le_rfl⟩ 1 = 0 ∧
      (bidifferentialPrecomp ⊤ (v ⊗ₜ[k] 1) (bidifferentialMul X ⊤)).1 ⟨⊤, le_rfl⟩ x 1 = 1 :=
  ⟨_, derivative k, coord k, nontrivial_line k, derivative_coord k, derivative_one k,
    (first_second_values k).1⟩

end Line

section Failing

/-- A multiple of a semilinear map `σ` of a field has finite order only if it is zero, when `σ`
moves some element. -/
theorem eq_zero_of_order {k A : Type*} [CommRing k] [Field A] [Algebra k A] (σ : A →ₐ[k] A)
    (a : A) (ha : σ a ≠ a) {n : ℕ} {c : A}
    (h : IsDifferentialOperatorLE A n (LinearMap.mulLeft k c ∘ₗ σ.toLinearMap)) : c = 0 := by
  induction n generalizing c with
  | zero =>
    have e : c * σ (a * 1) = a * (c * σ 1) := h a 1
    rw [mul_one, map_one, mul_one, mul_comm a c] at e
    by_contra hc
    exact ha (mul_left_cancel₀ hc e)
  | succ n ih =>
    have e : scalarCommutator (LinearMap.mulLeft k c ∘ₗ σ.toLinearMap) a =
        LinearMap.mulLeft k (c * (σ a - a)) ∘ₗ σ.toLinearMap :=
      LinearMap.ext fun m => by
        change c * σ (a * m) - a * (c * σ m) = c * (σ a - a) * σ m
        rw [map_mul]
        ring
    exact (mul_eq_zero.1 (ih (e ▸ h a))).resolve_right (sub_ne_zero.2 ha)

/-- The point `Spec ℂ` over `ℝ`. -/
abbrev point : Over (Spec (CommRingCat.of ℝ)) := specOver ℝ ℂ

/-- The functions on the whole point are the complex numbers. -/
def sectionsPoint : Γ(point.left, ⊤) ≃ₐ[ℝ] ℂ :=
  (AlgEquiv.ofRingEquiv (A₁ := ℂ) (A₂ := Γ(point.left, ⊤))
    (f := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv)
    fun _ => germ_injective fun x => (germ_algebraMap _ x).symm).symm

/-- Complex conjugation on the functions of the point. -/
def conjTop : Γ(point.left, ⊤) →ₐ[ℝ] Γ(point.left, ⊤) :=
  ((sectionsPoint.symm : ℂ →ₐ[ℝ] Γ(point.left, ⊤)).comp
    (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)).comp (sectionsPoint : Γ(point.left, ⊤) →ₐ[ℝ] ℂ)

open Classical in
/-- `(a, b) ↦ ā b` on the point, and zero on opens not containing it. -/
def conjMul : SectionwiseBilinear point ⊤ := fun V =>
  if h : (⊤ : point.left.Opens) ≤ V.1 then
    (LinearMap.mul ℝ Γ(point.left, V.1)).comp ((restrictSections point le_top).toLinearMap.comp
      (conjTop.toLinearMap.comp (restrictSections point h).toLinearMap))
  else 0

theorem conjMul_top (a b : Γ(point.left, ⊤)) : conjMul ⟨⊤, le_rfl⟩ a b = conjTop a * b := by
  rw [conjMul, dif_pos le_rfl]
  exact congrArg₂ (· * ·) ((restrictSections_self point ⊤ _).trans
    (congrArg conjTop (restrictSections_self point ⊤ a))) rfl

/-- The whole point is the only open containing it. -/
theorem top_le_of_mem {W : point.left.Opens} {x : point.left} (hx : x ∈ W) :
    (⊤ : point.left.Opens) ≤ W := fun y _ => by
  obtain rfl : y = x := Subsingleton.elim (α := PrimeSpectrum ℂ) y x
  exact hx

/-- `(a, b) ↦ ā b` on `Spec ℂ` over `ℝ` is bilinear over `ℝ` and linear over the functions in the
second argument, but not a differential operator in the first. -/
theorem conjMul_not_mem : conjMul ∉ bidifferentialOperatorsOn point ⊤ := fun h => by
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum ℂ) := inferInstance
  obtain ⟨W, hxW, n, hn⟩ := h.2 (show point.left from x) trivial
  have hW := top_le_of_mem hxW
  let i : Complex := Complex.I
  have hfield : IsField Γ(point.left, ⊤) :=
    sectionsPoint.toRingEquiv.toMulEquiv.isField (Field.toIsField ℂ)
  let := hfield.toField
  have ha : conjTop (sectionsPoint.symm i) ≠ sectionsPoint.symm i := fun e => by
    have e' : (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) i = i := by
      refine sectionsPoint.symm.injective (Eq.trans ?_ e)
      exact congrArg (fun z => sectionsPoint.symm (Complex.conjAe z))
        (sectionsPoint.apply_symm_apply i).symm
    have := congrArg Complex.im e'
    norm_num [i] at this
  refine one_ne_zero (eq_zero_of_order conjTop (sectionsPoint.symm i) ha (c := 1) (n := n) ?_)
  have hf : (conjMul ⟨⊤, le_rfl⟩).flip 1 = LinearMap.mulLeft ℝ 1 ∘ₗ conjTop.toLinearMap :=
    LinearMap.ext fun a => (conjMul_top a 1).trans ((mul_one _).trans (one_mul _).symm)
  exact hf ▸ (hn ⟨⊤, le_rfl⟩ hW 1).2

/-- `(a, b) ↦ ā b` commutes with restriction. -/
theorem conjMul_restrict (V W : {V : point.left.Opens // V ≤ ⊤}) (h : W.1 ≤ V.1)
    (a b : Γ(point.left, V.1)) :
    restrictSections point h (conjMul V a b) =
      conjMul W (restrictSections point h a) (restrictSections point h b) := by
  by_cases hW : (⊤ : point.left.Opens) ≤ W.1
  · simp only [conjMul, dif_pos (hW.trans h), dif_pos hW]
    change restrictSections point h (restrictSections point le_top
        (conjTop (restrictSections point (hW.trans h) a)) * b) =
      restrictSections point le_top (conjTop (restrictSections point hW
        (restrictSections point h a))) * restrictSections point h b
    rw [map_mul, restrictSections_restrictSections, restrictSections_restrictSections]
  · exact TopCat.Presheaf.IsSheaf.section_ext point.left.sheaf.2
      fun x hx => absurd (top_le_of_mem hx) hW

/-- `(a, b) ↦ ā b` is linear over the functions in the second argument. -/
theorem conjMul_order_second (V : {V : point.left.Opens // V ≤ ⊤}) (a : Γ(point.left, V.1)) :
    IsDifferentialOperatorLE Γ(point.left, V.1) 0 (conjMul V a) := by
  intro c m
  rw [conjMul]
  split
  · exact mul_left_comm _ c m
  · exact (smul_zero c).symm

/-- There is a family of bilinear maps commuting with restriction and linear over the functions in
the second argument that is not bidifferential. -/
theorem exists_not_mem : ∃ (X : Over (Spec (CommRingCat.of ℝ))) (Φ : SectionwiseBilinear X ⊤),
    (∀ (V W : {V : X.left.Opens // V ≤ ⊤}) (h : W.1 ≤ V.1) (a b : Γ(X.left, V.1)),
      restrictSections X h (Φ V a b) = Φ W (restrictSections X h a) (restrictSections X h b)) ∧
      (∀ V a, IsDifferentialOperatorLE Γ(X.left, V.1) 0 (Φ V a)) ∧
      Φ ∉ bidifferentialOperatorsOn X ⊤ :=
  ⟨point, conjMul, conjMul_restrict, conjMul_order_second, conjMul_not_mem⟩

end Failing

end

end ClassicalLanglands.BidifferentialTests
