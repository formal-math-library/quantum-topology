import Canon.AlgebraicTopology.Spectrum.StableStem
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.Lemmas.FoundationalLemmas.StableStem.Refinements
import Canon.Lemmas.QuadraticForm.SignedCount
import Canon.QuadraticForm.Arf

/-!
# Tests for the stable stems module

The unstable J-map is checked on the rotation of the plane, on products and under stabilisation.
For quadratic refinements over `ℤ/2` the tests give the two refinements of the hyperbolic plane,
the criterion for existence and their number. The Arf invariant is compared with the symplectic
basis formula, is additive and isometry invariant, and is complete for nondegenerate forms.
-/

open OnePoint Matrix

noncomputable section

namespace StableStem.Sanity

/-- The rotation by `π/2`, `e₁ ↦ e₂ ↦ -e₁`, as an element of `SO(2)`. -/
def rotation : specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], mem_specialUnitaryGroup_iff.mpr
    ⟨mem_unitaryGroup_iff.mpr (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, star_apply]),
      by simp [det_fin_two_of]⟩⟩

/-- Degenerate case: `J_m` of the identity isometry is the identity of `Sᵐ`.
Catalogue: ht-def-j-homomorphism-2. -/
theorem unstableJ_one (m : ℕ) :
    specialOrthogonalGroup.unstableJ m 1 = Homeomorph.refl _ := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v =>
    rw [specialOrthogonalGroup.unstableJ_coe]
    exact congrArg (fun w : Fin m → ℝ => (w : sphere m)) (one_mulVec v)

/-- `J₂` of the rotation by `π/2` sends `e₁` to `e₂` (it acts by `A`, not by `Aᵀ = A⁻¹`).
Catalogue: ht-def-j-homomorphism-2. -/
theorem unstableJ_rotation :
    specialOrthogonalGroup.unstableJ 2 rotation ((![1, 0] : Fin 2 → ℝ) : sphere 2) =
      ((![0, 1] : Fin 2 → ℝ) : sphere 2) := by
  rw [specialOrthogonalGroup.unstableJ_coe]
  congr 1
  ext i; fin_cases i <;> simp [rotation, mulVec, dotProduct, Fin.sum_univ_two]

/-- `J_m` is multiplicative: `J_m(A B) = J_m(A) ∘ J_m(B)` pointwise on `Sᵐ`.
Catalogue: ht-def-j-homomorphism-2. -/
theorem unstableJ_mul (m : ℕ) (A B : specialOrthogonalGroup (Fin m) ℝ) (x : sphere m) :
    specialOrthogonalGroup.unstableJ m (A * B) x =
      specialOrthogonalGroup.unstableJ m A (specialOrthogonalGroup.unstableJ m B x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v =>
    simp only [specialOrthogonalGroup.unstableJ_coe]
    exact congrArg (fun w : Fin m → ℝ => (w : sphere m)) (mulVec_mulVec v A.1 B.1).symm

/-- Stabilization: `J_{m+1}(diag(A, 1))` restricted along `Sᵐ ∧ S¹ → Sᵐ⁺¹` is `J_m(A) ∧ S¹`, so the
`J_m` form a map of sequential diagrams `SO(m) → ΩᵐSᵐ`.
Catalogue: ht-def-j-homomorphism-2. -/
theorem unstableJ_stabilize (m : ℕ) (A : specialOrthogonalGroup (Fin m) ℝ) (x : sphere m)
    (y : sphere 1) :
    sphereSmash m 1 (specialOrthogonalGroup.unstableJ m A x, y) =
      specialOrthogonalGroup.unstableJ (m + 1) (specialOrthogonalGroup.stabilize m A)
        (sphereSmash m 1 (x, y)) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe a =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b =>
      have key : Fin.append (A.1 *ᵥ a) b = Matrix.stabilize 1 A.1 *ᵥ Fin.append a b := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [Matrix.stabilize, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec,
            Function.comp_def]
        · simp [Matrix.stabilize, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec,
            Function.comp_def]
      exact congrArg (fun w : Fin (m + 1) → ℝ => (w : sphere (m + 1))) key

/-- The hyperbolic form `((x, y), (x', y')) ↦ x y' + y x'` on `ℤ/2 × ℤ/2`. -/
def hyperbolic : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) :=
  LinearMap.BilinForm.linMulLin (LinearMap.fst _ _ _) (LinearMap.snd _ _ _) +
    LinearMap.BilinForm.linMulLin (LinearMap.snd _ _ _) (LinearMap.fst _ _ _)

/-- The quadratic form `(x, y) ↦ x y`. -/
def xyForm : QuadraticForm (ZMod 2) (ZMod 2 × ZMod 2) :=
  QuadraticMap.linMulLin (LinearMap.fst _ _ _) (LinearMap.snd _ _ _)

/-- The quadratic form `(x, y) ↦ x² + x y + y²`. -/
def anisotropicForm : QuadraticForm (ZMod 2) (ZMod 2 × ZMod 2) :=
  QuadraticMap.linMulLin (LinearMap.fst _ _ _) (LinearMap.fst _ _ _) + xyForm +
    QuadraticMap.linMulLin (LinearMap.snd _ _ _) (LinearMap.snd _ _ _)

/-- `(x, y) ↦ x y` is a quadratic refinement of the hyperbolic form.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem xyForm_refines :
    ∃ r : hyperbolic.QuadraticRefinement, ∀ v, r.toQuadraticForm v = v.1 * v.2 :=
  ⟨⟨xyForm, LinearMap.ext₂ fun v w => by revert v w; decide⟩, fun _ => rfl⟩

/-- `(x, y) ↦ x² + x y + y²` is a quadratic refinement of the hyperbolic form.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem anisotropicForm_refines :
    ∃ r : hyperbolic.QuadraticRefinement, r.toQuadraticForm = anisotropicForm :=
  ⟨⟨anisotropicForm, LinearMap.ext₂ fun v w => by revert v w; decide⟩, rfl⟩

/-- The zero form is not a quadratic refinement of the hyperbolic form.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem zero_not_refines (r : hyperbolic.QuadraticRefinement) : r.toQuadraticForm ≠ 0 := by
  intro h
  have := congrArg (fun B : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) => B (1, 0) (0, 1))
    r.polarBilin_eq
  rw [h] at this
  exact absurd this (by decide)

/-- The Arf invariant of the zero form on the zero space is `0` (a framed `S²` bounds).
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem arf_punit (q : QuadraticForm (ZMod 2) PUnit) : q.arf = 0 := by
  have h : ∀ x : PUnit, q x = 0 := fun x => by
    rw [Subsingleton.elim x 0, QuadraticMap.map_zero]
  simp [QuadraticMap.arf, h]

/-- The split refinement `x y` of the hyperbolic plane has Arf invariant `0`.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem arf_xyForm : xyForm.arf = 0 := by decide

/-- The anisotropic refinement `x² + x y + y²` has Arf invariant `1`.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem arf_anisotropicForm : anisotropicForm.arf = 1 := by decide

/-- A quadratic refinement `q` of `b` satisfies `q (x + y) = q x + q y + b x y`.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem refinement_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {b : LinearMap.BilinForm (ZMod 2) V} (r : b.QuadraticRefinement) (x y : V) :
    r.toQuadraticForm (x + y) = r.toQuadraticForm x + r.toQuadraticForm y + b x y := by
  have h := congrArg (fun B : LinearMap.BilinForm (ZMod 2) V => B x y) r.polarBilin_eq
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at h
  linear_combination h

/-- For every quadratic refinement `q` of the hyperbolic form, the invariant is the classical
Arf invariant `q(a) q(b)` of the symplectic basis `a = (1, 0)`, `b = (0, 1)`.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem arf_hyperbolic_refinement (r : hyperbolic.QuadraticRefinement) :
    r.toQuadraticForm.arf = r.toQuadraticForm (1, 0) * r.toQuadraticForm (0, 1) := by
  have h11 : r.toQuadraticForm (1, 1) =
      r.toQuadraticForm (1, 0) + r.toQuadraticForm (0, 1) + 1 := by
    have h := refinement_add r (1, 0) (0, 1)
    have h' : hyperbolic (1, 0) (0, 1) = 1 := by decide
    rw [h'] at h
    exact h
  have key : ∀ v : ZMod 2 × ZMod 2, r.toQuadraticForm v =
      r.toQuadraticForm (1, 0) * v.1 + r.toQuadraticForm (0, 1) * v.2 + v.1 * v.2 := by
    rintro ⟨x, y⟩
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    have hy : y = 0 ∨ y = 1 := by revert y; decide
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · have h0 : r.toQuadraticForm ((0 : ZMod 2), (0 : ZMod 2)) = 0 :=
        QuadraticMap.map_zero r.toQuadraticForm
      rw [h0]
      ring
    · ring
    · ring
    · rw [h11]
      ring
  have gen : ∀ (a b : ZMod 2) (f : ZMod 2 × ZMod 2 → ZMod 2),
      (∀ v, f v = a * v.1 + b * v.2 + v.1 * v.2) →
      (if (Finset.univ.filter fun x => f x = 0).card < (Finset.univ.filter fun x => f x = 1).card
        then (1 : ZMod 2) else 0) = a * b := by
    intro a b f hf
    obtain rfl : f = fun v => a * v.1 + b * v.2 + v.1 * v.2 := funext hf
    revert a b
    decide
  exact gen _ _ (fun v => r.toQuadraticForm v) key

/-- Agreement of `SymmetricSpectrum.stableStem` with the source's definition of the `l`-stem: it is
the colimit of the sequence whose `j`-th term, for `m = (-l)₊ + j + 2`, is `π_{l+m}(Sᵐ)` (the cube
dimension `l₊ + j + 2` equals `l + m`), with transition maps the suspension homomorphisms
`π_{l+m}(Sᵐ) → π_{l+m+1}(Sᵐ⁺¹)`, `[p] ↦ [p ∧ S¹]` along `Sᵐ ∧ S¹ ≅ Sᵐ⁺¹` (`sphereSmash m 1`).
The tail `m ≥ (-l)₊ + 2` is cofinal, so the colimit is the one over all `m`.
Catalogue: ht-def-stable-stem. -/
theorem stableStem_agreement (l : ℤ) :
    SymmetricSpectrum.stableStem l =
        CategoryTheory.Limits.colimit (SymmetricSpectrum.stableStemLevels l) ∧
    ∀ j : ℕ, ((l.toNat + j + 2 : ℕ) : ℤ) = l + ((-l).toNat + j + 2 : ℕ) ∧
      (SymmetricSpectrum.stableStemLevels l).obj j = AddCommGrpCat.of
        (Additive (HomotopyGroup (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞)) ∧
      (SymmetricSpectrum.stableStemLevels l).map (CategoryTheory.homOfLE (Nat.le_add_right j 1)) =
        AddCommGrpCat.ofHom (SymmetricSpectrum.stabilizationHom (Y := sphere) (fun _ => ∞)
          (fun n x t => sphereSmash n 1 (x, t))
          (fun n => Continuous.continuousGeneratedBy (sphereSmash n 1).continuous)
          (fun _ _ => rfl) (fun _ x => by cases x <;> rfl)
          (l.toNat + j) ((-l).toNat + j + 2)).toAdditive :=
  ⟨rfl, fun j => ⟨by omega, rfl, CategoryTheory.Functor.ofSequence_map_homOfLE_succ _ j⟩⟩

/-! ### The Arf invariant in all dimensions -/

section Arf

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [AddCommGroup W]
  [Module (ZMod 2) W] [Fintype W]

/-- Agreement with `QuadraticForm.arfInvariant`, whose value is `⊤` when the form takes the
values `0` and `1` equally often: `QuadraticMap.arf` is that invariant with `0` in the place
of `⊤`. -/
theorem arf_eq_untopD_arfInvariant (q : QuadraticForm (ZMod 2) V) :
    q.arf = (QuadraticForm.arfInvariant q).untopD 0 := by
  unfold QuadraticMap.arf QuadraticForm.arfInvariant
  split_ifs <;> first | rfl | omega

/-- A form which vanishes on the radical of its polar form, in particular a form whose polar
form is nondegenerate, does not take the values `0` and `1` equally often. -/
theorem arfInvariant_ne_top_of_proper (q : QuadraticForm (ZMod 2) V)
    (hq : ∀ r, (∀ v, QuadraticMap.polar q r v = 0) → q r = 0) :
    QuadraticForm.arfInvariant q ≠ ⊤ := fun h => by
  have h0 : QuadraticForm.signedCount q = 0 :=
    QuadraticForm.signClass_eq_top_iff.mp ((QuadraticForm.majority_eq_signClass q).symm.trans h)
  obtain ⟨r, hr, hr1⟩ := (QuadraticForm.signedCount_eq_zero_iff q).mp h0
  rw [hq r hr] at hr1
  exact zero_ne_one hr1

/-- For a form which vanishes on the radical of its polar form the two invariants agree. -/
theorem coe_arf_eq_arfInvariant (q : QuadraticForm (ZMod 2) V)
    (hq : ∀ r, (∀ v, QuadraticMap.polar q r v = 0) → q r = 0) :
    (q.arf : WithTop (ZMod 2)) = QuadraticForm.arfInvariant q := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (arfInvariant_ne_top_of_proper q hq)
  rw [arf_eq_untopD_arfInvariant, ← ha]
  rfl

/-- The classical formula in every dimension: the Arf invariant is the sum of the products
`q (a i) * q (b i)` over any symplectic basis `a 1, b 1, …, a n, b n` of the polar form. -/
theorem arf_of_symplecticBasis {n : ℕ} (q : QuadraticForm (ZMod 2) V)
    (B : Module.Basis (Fin n ⊕ Fin n) (ZMod 2) V)
    (haa : ∀ i j, QuadraticMap.polar q (B (Sum.inl i)) (B (Sum.inl j)) = 0)
    (hbb : ∀ i j, QuadraticMap.polar q (B (Sum.inr i)) (B (Sum.inr j)) = 0)
    (hab : ∀ i j, QuadraticMap.polar q (B (Sum.inl i)) (B (Sum.inr j)) =
      if i = j then 1 else 0) :
    q.arf = ∑ i, q (B (Sum.inl i)) * q (B (Sum.inr i)) := by
  have h : QuadraticForm.arfInvariant q =
      ((∑ i, q (B (Sum.inl i)) * q (B (Sum.inr i)) : ZMod 2) : WithTop (ZMod 2)) := by
    refine (QuadraticForm.majority_eq_signClass q).trans ?_
    rw [QuadraticForm.signedCount_of_symplecticBasis q B haa hbb hab]
    exact QuadraticForm.signClass_pos_mul_zmodTwoSign (by positivity) _
  rw [arf_eq_untopD_arfInvariant, h]
  rfl

/-- Isometric forms have the same Arf invariant. -/
theorem arf_isometryEquiv {q₁ : QuadraticForm (ZMod 2) V} {q₂ : QuadraticForm (ZMod 2) W}
    (e : QuadraticMap.IsometryEquiv q₁ q₂) : q₁.arf = q₂.arf := by
  have h : QuadraticForm.arfInvariant q₁ = QuadraticForm.arfInvariant q₂ := by
    refine (QuadraticForm.majority_eq_signClass q₁).trans
      (Eq.trans ?_ (QuadraticForm.majority_eq_signClass q₂).symm)
    rw [QuadraticForm.signedCount_congr q₁ q₂ e.toEquiv fun v => e.map_app v]
  rw [arf_eq_untopD_arfInvariant, arf_eq_untopD_arfInvariant, h]

/-- The Arf invariant is additive for orthogonal sums of forms which vanish on the radicals of
their polar forms, in particular of forms whose polar forms are nondegenerate. -/
theorem arf_prod (q₁ : QuadraticForm (ZMod 2) V) (q₂ : QuadraticForm (ZMod 2) W)
    (h₁ : ∀ r, (∀ v, QuadraticMap.polar q₁ r v = 0) → q₁ r = 0)
    (h₂ : ∀ r, (∀ v, QuadraticMap.polar q₂ r v = 0) → q₂ r = 0) :
    (q₁.prod q₂).arf = q₁.arf + q₂.arf := by
  have h : QuadraticForm.arfInvariant (q₁.prod q₂) =
      QuadraticForm.arfInvariant q₁ + QuadraticForm.arfInvariant q₂ := by
    refine (QuadraticForm.majority_eq_signClass _).trans ?_
    rw [QuadraticForm.signedCount_prod, QuadraticForm.signClass_mul]
    exact congrArg₂ _ (QuadraticForm.majority_eq_signClass q₁).symm
      (QuadraticForm.majority_eq_signClass q₂).symm
  rw [arf_eq_untopD_arfInvariant, h, ← coe_arf_eq_arfInvariant q₁ h₁,
    ← coe_arf_eq_arfInvariant q₂ h₂, ← WithTop.coe_add]
  rfl

/-- The orthogonal sum of two anisotropic planes has Arf invariant `1 + 1 = 0`. -/
theorem arf_anisotropicForm_prod : (anisotropicForm.prod anisotropicForm).arf = 0 := by
  have h : ∀ r, (∀ v, QuadraticMap.polar anisotropicForm r v = 0) → anisotropicForm r = 0 := by
    decide
  rw [arf_prod _ _ h h, arf_anisotropicForm]
  decide

end Arf

/-! ### How many refinements a form has, and what the invariant separates -/

section Refinements

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

/-- A form has a quadratic refinement exactly when it is alternating. -/
theorem refinement_exists_iff_isAlt (b : LinearMap.BilinForm (ZMod 2) V) :
    Nonempty b.QuadraticRefinement ↔ b.IsAlt :=
  FoundationalLemmas.StableStem.nonempty_refinement_iff

/-- A function `f` with `f (x + y) = f x + f y + b x y`, the source's quadratic function, is the
quadratic form of exactly one refinement of `b`. -/
theorem refinement_of_function {b : LinearMap.BilinForm (ZMod 2) V} (f : V → ZMod 2)
    (hf : ∀ x y, f (x + y) = f x + f y + b x y) :
    ∃! r : b.QuadraticRefinement, ∀ x, r.toQuadraticForm x = f x :=
  FoundationalLemmas.StableStem.existsUnique_refinement_of_add f hf

/-- An alternating form on a space of dimension `d` has exactly `2 ^ d` refinements. -/
theorem refinement_count [FiniteDimensional (ZMod 2) V] (b : LinearMap.BilinForm (ZMod 2) V)
    (hb : b.IsAlt) : Nat.card b.QuadraticRefinement = 2 ^ Module.finrank (ZMod 2) V :=
  FoundationalLemmas.StableStem.card_refinement hb

/-- The torus has four refinements of its intersection form. -/
theorem refinement_count_hyperbolic : Nat.card hyperbolic.QuadraticRefinement = 4 := by
  rw [refinement_count hyperbolic fun v => by revert v; decide]
  simp

/-- The Arf invariant is complete: refinements of nondegenerate forms on spaces of the same
cardinality are isometric exactly when their invariants agree. -/
theorem arf_complete [Fintype V] [Fintype W] {b : LinearMap.BilinForm (ZMod 2) V}
    {c : LinearMap.BilinForm (ZMod 2) W} (r : b.QuadraticRefinement) (s : c.QuadraticRefinement)
    (hb : b.Nondegenerate) (hc : c.Nondegenerate) (hcard : Fintype.card V = Fintype.card W) :
    r.toQuadraticForm.arf = s.toQuadraticForm.arf ↔
      Nonempty (r.toQuadraticForm.IsometryEquiv s.toQuadraticForm) :=
  FoundationalLemmas.StableStem.arf_eq_iff_nonempty_isometryEquiv r s hb hc hcard

/-- A form that takes both values equally often, here `x ↦ x²` on `ℤ/2`, gets the value `0`. -/
theorem arf_tie : (QuadraticMap.sq (R := ZMod 2)).arf = 0 := by decide

end Refinements

end StableStem.Sanity

end
