/-
Tests for the graded Lie algebra of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Graded
import Canon.Lemmas.Checks.CylinderLieCompletion
import Canon.Lemmas.FurtherTheory.HomologyCylinders.CommutatorOrder
import Canon.Lemmas.FurtherTheory.HomologyCylinders.HeisenbergGraded
import Canon.Lemmas.FurtherTheory.HomologyCylinders.LowestCoefficient
import Canon.Lemmas.FurtherTheory.HomologyCylinders.YSurgeryOrder
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests for the graded Lie algebra of homology cylinders

The constructions for a monoid with relations, computed for the discrete Heisenberg group; then the
homology cylinders with their `Y_k`-equivalences: `Gr^Y C ⊗ ℚ` is the sum of the spaces
`(C[k]/Y_{k+1}) ⊗ ℚ`, when two classes agree, and what the bracket is, also on their product.
-/

noncomputable section

open scoped DirectSum TensorProduct commutatorElement

namespace FiniteTypeFoundations.CylinderLie.GradedSanity

open CongruenceFiltration FurtherTheory.HomologyCylinders

section FilteredMonoid

variable {M : Type*} [Monoid M]

/-- **The pieces are the groups tensored with `ℚ`.**  When the elements of degree `k`, with the
relation of the next degree, form an abelian group `A k`, the piece of degree `k` is `ℚ ⊗ A k`. -/
theorem exists_equiv_of_groups {r : ℕ → M → M → Prop} {A : ℕ+ → Type*} [∀ k, AddCommGroup (A k)]
    (π : ∀ k : ℕ+, {x // r k x 1} → A k) (hsurj : ∀ k, Function.Surjective (π k))
    (hπ : ∀ (k : ℕ+) (x y z : {x // r k x 1}), r (k + 1) (x * y) z ↔ π k x + π k y = π k z) :
    ∃ e : (⨁ k, RationalPiece r k) ≃ₗ[ℚ] ⨁ k, ℚ ⊗[ℤ] A k, ∀ k x hx,
      e (RationalPiece.generator r k x hx) =
        DirectSum.of (fun k => ℚ ⊗[ℤ] A k) k (1 ⊗ₜ π k ⟨x, hx⟩) := by
  have hadd : ∀ k x y z, π k x + π k y = π k z → RationalPiece.generator r k x x.2 +
      RationalPiece.generator r k y y.2 = RationalPiece.generator r k z z.2 :=
    fun k x y z h => RationalPiece.generator_add _ _ _ ((hπ k x y z).2 h)
  obtain ⟨φ, hφ⟩ := RationalPiece.exists_linearMap (r := r) (V := ⨁ k, ℚ ⊗[ℤ] A k)
    (fun k x hx => DirectSum.of (fun k => ℚ ⊗[ℤ] A k) k (1 ⊗ₜ π k ⟨x, hx⟩))
    fun k x y z hx hy hz h => by
      rw [← map_add, ← TensorProduct.tmul_add, (hπ k ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).1 h]
  choose s hs using hsurj
  let ψ : (⨁ k, ℚ ⊗[ℤ] A k) →ₗ[ℚ] ⨁ k, RationalPiece r k := DirectSum.toModule ℚ ℕ+ _ fun k =>
    LinearMap.liftBaseChange ℚ (AddMonoidHom.mk'
      (fun a => RationalPiece.generator r k (s k a) (s k a).2) fun a b =>
        (hadd k _ _ _ (by rw [hs, hs, hs])).symm).toIntLinearMap
  have hψ : ∀ k x, ψ (DirectSum.of (fun k => ℚ ⊗[ℤ] A k) k (1 ⊗ₜ π k x)) =
      RationalPiece.generator r k x x.2 := fun k x => by
    refine (DirectSum.toModule_lof ℚ k _).trans
      ((LinearMap.liftBaseChange_tmul _ _ _ _).trans ((one_smul ℚ _).trans ?_))
    have h0 := hadd k (s k 0) (s k 0) (s k 0) (by rw [hs, add_zero])
    rw [add_eq_left] at h0
    exact (add_zero _).symm.trans ((congrArg _ h0.symm).trans (hadd k _ _ x (by
      rw [hs, hs, add_zero])))
  refine ⟨.ofLinearMap φ ψ (DirectSum.linearMap_ext ℚ fun k => ?_)
    (RationalPiece.hom_ext fun k x hx => (congrArg ψ (hφ k x hx)).trans (hψ k ⟨x, hx⟩)), hφ⟩
  refine TensorProduct.AlgebraTensorModule.ext fun q a => ?_
  have e : q ⊗ₜ[ℤ] a = q • ((1 : ℚ) ⊗ₜ[ℤ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, ← hs k a]
  exact congrArg (q • ·) ((congrArg φ (hψ k (s k a))).trans (hφ k _ _))

variable (T : CongruenceFiltration M)

/-- The class of a product is the sum of the classes. -/
theorem pieceClass_mul (k : ℕ+) (x y : M) (hx : T.rel k x 1) (hy : T.rel k y 1)
    (hxy : T.rel k (x * y) 1) :
    pieceClass T k (x * y) hxy = pieceClass T k x hx + pieceClass T k y hy := by
  simp only [pieceClass, ← map_add, ← ofMul_mul]
  congr 2
  exact Subtype.ext (map_mul (T.unitsMk k) x y)

/-- The class of the unit is `0`. -/
theorem pieceClass_one (k : ℕ+) : pieceClass T k 1 ((T.rel k).refl 1) = 0 := by
  have h : (⟨T.unitsMk k 1, 1, rfl, (T.rel k).refl 1⟩ : T.gradedPiece k) = 1 :=
    Subtype.ext (map_one (T.unitsMk k))
  simp only [pieceClass, h, ofMul_one, map_zero]

/-- The rational class of the unit is `0`. -/
theorem rationalPieceClass_one (k : ℕ+) : rationalPieceClass T k 1 ((T.rel k).refl 1) = 0 := by
  rw [rationalPieceClass, pieceClass_one]
  exact TensorProduct.tmul_zero _ _

/-- Elements of `C[k]` have the same class exactly when they are congruent of order `k + 1`. -/
theorem pieceClass_eq_iff (k : ℕ+) (x y : M) (hx : T.rel k x 1) (hy : T.rel k y 1) :
    pieceClass T k x hx = pieceClass T k y hy ↔ T.rel ((k : ℕ) + 1) x y := by
  rw [pieceClass, pieceClass, (DirectSum.of_injective k).eq_iff, Additive.ofMul.injective.eq_iff,
    Subtype.ext_iff, Aux.unitsMk_eq_iff]

/-- The class of a power is the multiple of the class. -/
theorem pieceClass_pow (k : ℕ+) (x : M) (hx : T.rel k x 1) (n : ℕ) (hn : T.rel k (x ^ n) 1) :
    pieceClass T k (x ^ n) hn = n • pieceClass T k x hx := by
  simp only [pieceClass, ← map_nsmul, ← ofMul_pow]
  congr 2
  exact Subtype.ext (map_pow (T.unitsMk k) x n)

/-- Rational classes agree exactly when powers of the elements are congruent. -/
theorem rationalPieceClass_eq_iff (k : ℕ+) (x y : M) (hx : T.rel k x 1) (hy : T.rel k y 1) :
    rationalPieceClass T k x hx = rationalPieceClass T k y hy ↔
      ∃ n : ℕ, n ≠ 0 ∧ T.rel ((k : ℕ) + 1) (x ^ n) (y ^ n) := by
  have hpow : ∀ (z : M) (n : ℕ), T.rel k z 1 → T.rel k (z ^ n) 1 := fun z n hz => by
    simpa using (T.rel k).pow n hz
  have hiff : ∀ n : ℕ, n • pieceClass T k x hx = n • pieceClass T k y hy ↔
      T.rel ((k : ℕ) + 1) (x ^ n) (y ^ n) := fun n => by
    rw [← pieceClass_pow T k x hx n (hpow x n hx), ← pieceClass_pow T k y hy n (hpow y n hy),
      pieceClass_eq_iff]
  refine (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ T.AssociatedGraded 1)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨c, hc⟩, h⟩
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    refine ⟨c.natAbs, Int.natAbs_ne_zero.2 hc0, (hiff _).1 ?_⟩
    replace h : c • pieceClass T k x hx = c • pieceClass T k y hy := h
    rcases Int.natAbs_eq c with h' | h' <;> rw [h'] at h
    · simpa only [natCast_zsmul] using h
    · simpa only [neg_smul, natCast_zsmul, neg_inj] using h
  · rintro ⟨n, hn, h⟩
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hn)⟩, ?_⟩
    change (n : ℤ) • pieceClass T k x hx = (n : ℤ) • pieceClass T k y hy
    simpa only [natCast_zsmul] using (hiff n).2 h

end FilteredMonoid

section Examples

/-- **An example where all is computed.**  For the discrete Heisenberg group `ℤ² × ℤ` the sum of the
pieces is `ℚ³`, the classes are the coordinates, the centre being the part of degree two, and the
bracket is the Heisenberg bracket.  The bracket and the classes of `Gr^Y C ⊗ ℚ` are the same
constructions for the homology cylinders and the `Y_k`-equivalences. -/
theorem heisenberg {r : ℕ → TwoStep.Elt → TwoStep.Elt → Prop}
    (hr : ∀ (k : ℕ+) x y, TwoStep.filtration.rel k x y ↔ r k x y) :
    (∃ e : (⨁ k, RationalPiece r k) ≃ₗ[ℚ] ℚ × ℚ × ℚ,
      (∀ x hx, e (RationalPiece.generator r 1 x hx) = ((x.base.1 : ℚ), (x.base.2 : ℚ), 0)) ∧
      (∀ x hx, e (RationalPiece.generator r 2 x hx) = (0, 0, (x.centre : ℚ))) ∧
      ∀ u v, e (RationalPiece.bracket hr u v) =
        (0, 0, (e u).1 * (e v).2.1 - (e u).2.1 * (e v).1)) ∧
    ∀ {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T),
      rationalBracket hT = RationalPiece.bracket hT.2 ∧
        rationalClass hT = RationalPiece.generator YEquivalent := by
  refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨e, he, hB⟩ := RationalPiece.exists_bracketEquiv hr
  obtain ⟨f, h₁, h₂, hf⟩ := FurtherTheory.Heisenberg.exists_coordinates ℚ
  exact ⟨e.trans f, fun x hx => (congrArg f (he 1 x hx)).trans (h₁ x ((hr 1 x 1).2 hx)),
    fun x hx => (congrArg f (he 2 x hx)).trans (h₂ x ((hr 2 x 1).2 hx)),
    fun u v => (congrArg f (hB u v)).trans (hf _ _)⟩

/-- The same example over the integers: the graded Lie ring of the Heisenberg group is `ℤ³`. -/
theorem heisenberg_integral :
    (∃ e : TwoStep.filtration.AssociatedGraded ≃+ ℤ × ℤ × ℤ,
      (∀ x hx, e (pieceClass _ 1 x hx) = (x.base.1, x.base.2, 0)) ∧
      (∀ x hx, e (pieceClass _ 2 x hx) = (0, 0, x.centre)) ∧
      ∀ u v, e ⁅u, v⁆ = (0, 0, (e u).1 * (e v).2.1 - (e u).2.1 * (e v).1)) ∧
    ∀ {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T) k x hx,
      gradedClass hT k x hx = pieceClass T k x ((hT.2 k x 1).2 hx) :=
  ⟨FurtherTheory.Heisenberg.exists_intCoordinates, fun _ _ _ _ => rfl⟩

end Examples

section Cylinders

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)}

/-- **The source's case**: two cylinders of `C[k]` have the same class in `Gr^Y C` exactly when they
are `Y_{k+1}`-equivalent. -/
theorem gradedClass_eq_iff (h : IsYFiltration T) (k : ℕ+) (x y : Cylinder g) (hx : x ∈ yTerm g k)
    (hy : y ∈ yTerm g k) :
    gradedClass h k x hx = gradedClass h k y hy ↔ YEquivalent ((k : ℕ) + 1) x y :=
  (pieceClass_eq_iff T k x y _ _).trans (h.2 (k + 1) x y)

/-- **The source's case**: the Lie algebra `Gr^Y C ⊗ ℚ` is the graded Lie ring `⊕ C[k]/Y_{k+1}` of
the filtration `T` tensored with `ℚ`, and the classes correspond. -/
theorem exists_lieEquiv (h : IsYFiltration T) :
    ∃ e : RationalGr h ≃ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded,
      (∀ k x hx, e (rationalClass h k x hx) = 1 ⊗ₜ gradedClass h k x hx) ∧
      ∀ u v, e (rationalBracket h u v) = ⁅e u, e v⁆ :=
  RationalPiece.exists_bracketEquiv h.2

/-- **The source's case**: cylinders `x` and `y` of `C[k]` have the same class in `Gr^Y C ⊗ ℚ`
exactly when `x ^ n` and `y ^ n` are `Y_{k+1}`-equivalent for some `n ≠ 0`. -/
theorem rationalClass_eq_iff (h : IsYFiltration T) (k : ℕ+) (x y : Cylinder g) (hx : x ∈ yTerm g k)
    (hy : y ∈ yTerm g k) :
    rationalClass h k x hx = rationalClass h k y hy ↔
      ∃ n : ℕ, n ≠ 0 ∧ YEquivalent ((k : ℕ) + 1) (x ^ n) (y ^ n) := by
  obtain ⟨e, he, -⟩ := exists_lieEquiv h
  rw [← e.injective.eq_iff, he, he]
  exact (rationalPieceClass_eq_iff T k x y _ _).trans
    (exists_congr fun n => and_congr_right fun _ => h.2 (k + 1) (x ^ n) (y ^ n))

/-- **The source's case**: stacking two cylinders of `C[k]` adds their classes. -/
theorem gradedClass_mul (h : IsYFiltration T) (k : ℕ+) (x y : Cylinder g) (hx : x ∈ yTerm g k)
    (hy : y ∈ yTerm g k) :
    ∃ hxy : x * y ∈ yTerm g k,
      gradedClass h k (x * y) hxy = gradedClass h k x hx + gradedClass h k y hy ∧
        rationalClass h k (x * y) hxy = rationalClass h k x hx + rationalClass h k y hy := by
  have hxy : T.rel k (x * y) 1 := by
    simpa using (T.rel k).mul ((h.2 k x 1).2 hx) ((h.2 k y 1).2 hy)
  exact ⟨(h.2 k _ 1).1 hxy, pieceClass_mul T k x y ((h.2 k x 1).2 hx) ((h.2 k y 1).2 hy) hxy,
    (RationalPiece.generator_add _ _ _ (.refl _)).symm⟩

/-- The product cylinder lies in every `C[k]`, and its class is zero. -/
theorem rationalClass_one (h : IsYFiltration T) (k : ℕ+) :
    ∃ h1 : (1 : Cylinder g) ∈ yTerm g k, rationalClass h k 1 h1 = 0 := by
  have h1 : (1 : Cylinder g) ∈ yTerm g k := .refl _
  obtain ⟨h2, -, e⟩ := gradedClass_mul h k 1 1 h1 h1
  exact ⟨h1, add_eq_left.1 (e.symm.trans (by congr 1; exact mul_one 1))⟩

/-- **The source's case**: in genus three and more some cylinder of `C[1]` has a class in
`Gr^Y C ⊗ ℚ` that is not zero, so this Lie algebra is not trivial. -/
theorem exists_rationalClass_ne_zero (hg : 3 ≤ g) (h : IsYFiltration T) :
    ∃ x, ∃ hx : x ∈ yTerm g 1, rationalClass h 1 x hx ≠ 0 := by
  obtain ⟨x, hx, hn⟩ := exists_yEquivalent_one_forall_pow_not_yEquivalent hg
  refine ⟨x, hx, fun h0 => ?_⟩
  obtain ⟨h1, e⟩ := rationalClass_one h 1
  obtain ⟨n, hn0, hxn⟩ := (rationalClass_eq_iff h 1 x 1 hx h1).1 (h0.trans e.symm)
  rw [one_pow] at hxn
  exact hn n hn0 _ le_rfl hxn

/-- **The source's case**: `Gr^Y C ⊗ ℚ` is presented by the `Y_k`-equivalences alone.  It has a
generator `{x}` of degree `k ≥ 1` for every `x` in `C[k]`, and the relations `{x} + {y} = {z}` for
`x`, `y`, `z` in `C[k]` with `x y` `Y_{k+1}`-equivalent to `z`. -/
theorem exists_presentedEquiv (h : IsYFiltration T) :
    ∃ e : PresentedGraded (fun k => YEquivalent (g := g) k) ≃ₗ[ℚ] RationalGr h,
      ∀ (k : ℕ+) x (hx : x ∈ yTerm g k),
        e (PresentedGraded.of k x hx) = rationalClass h k x hx := by
  obtain ⟨e, he⟩ := T.exists_presentedEquiv h.2
  obtain ⟨f, hf, -⟩ := exists_lieEquiv h
  exact ⟨e.trans f.symm, fun k x hx => f.symm_apply_eq.2 ((he k x hx).trans (hf k x hx).symm)⟩

/-- **The source's case**: linear maps from `Gr^Y C ⊗ ℚ` to `V` are the families of functions on the
`C[k]` that turn stacking into addition and agree on `Y_{k+1}`-equivalent cylinders. -/
theorem existsUnique_linearMap (h : IsYFiltration T) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ℕ+ → Cylinder g → V)
    (hmul : ∀ k : ℕ+, ∀ x ∈ yTerm g k, ∀ y ∈ yTerm g k, f k (x * y) = f k x + f k y)
    (hcongr : ∀ k : ℕ+, ∀ x ∈ yTerm g k, ∀ y ∈ yTerm g k,
      YEquivalent ((k : ℕ) + 1) x y → f k x = f k y) :
    ∃! φ : RationalGr h →ₗ[ℚ] V,
      ∀ (k : ℕ+) x (hx : x ∈ yTerm g k), φ (rationalClass h k x hx) = f k x := by
  obtain ⟨φ, hφ⟩ := RationalPiece.exists_linearMap (r := YEquivalent (g := g)) (fun k x _ => f k x)
    fun k x y z hx hy hz hxy => by
      rw [← hmul k x hx y hy]
      exact hcongr k _ (gradedClass_mul h k x y hx hy).1 z hz hxy
  exact ⟨φ, hφ, fun ψ hψ => RationalPiece.hom_ext fun k x hx => (hψ k x hx).trans (hφ k x hx).symm⟩

/-- **The source's case**: the classes of the cylinders in the `C[k]` span `Gr^Y C ⊗ ℚ`. -/
theorem span_rationalClass (h : IsYFiltration T) :
    Submodule.span ℚ {u : RationalGr h | ∃ k x hx, u = rationalClass h k x hx} = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span ℚ _), LinearMap.ker_eq_top]
  exact RationalPiece.hom_ext fun k x hx => (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨k, x, hx, rfl⟩)

/-- The part of degree `k` of `Gr^Y C ⊗ ℚ`: the span of the classes of the cylinders in `C[k]`. -/
def degreePart (h : IsYFiltration T) (k : ℕ+) : Submodule ℚ (RationalGr h) :=
  Submodule.span ℚ {u | ∃ x, ∃ hx : x ∈ yTerm g k, u = rationalClass h k x hx}

/-- The projection to the part of degree `k`. -/
theorem exists_projection (h : IsYFiltration T) (k : ℕ+) :
    ∃ p : RationalGr h →ₗ[ℚ] RationalGr h, (∀ u ∈ degreePart h k, p u = u) ∧
      ∀ j ≠ k, ∀ u ∈ degreePart h j, p u = 0 := by
  classical
  obtain ⟨p, hp, -⟩ := existsUnique_linearMap h (V := RationalGr h)
    (fun j x => if hx : j = k ∧ x ∈ yTerm g k then rationalClass h k x hx.2 else 0)
    (fun j x hx y hy => by
      obtain ⟨hxy, -, e⟩ := gradedClass_mul h j x y hx hy
      by_cases hj : j = k
      · subst hj
        simp only [true_and, hx, hy, hxy, dif_pos, e]
      · simp [hj])
    (fun j x hx y hy hxy => by
      by_cases hj : j = k
      · subst hj
        simp only [true_and, hx, hy, dif_pos]
        exact (rationalClass_eq_iff h j x y hx hy).2 ⟨1, one_ne_zero, by simpa using hxy⟩
      · simp [hj])
  refine ⟨p, fun u hu => ?_, fun j hj u hu => ?_⟩
  · refine (LinearMap.eqOn_span (f := p) (g := LinearMap.id) ?_) hu
    rintro _ ⟨x, hx, rfl⟩
    simp [hp k x hx, hx]
  · refine (LinearMap.eqOn_span (f := p) (g := 0) ?_) hu
    rintro _ ⟨x, hx, rfl⟩
    simp [hp j x hx, hj]

/-- **The source's case**: `Gr^Y C ⊗ ℚ` is the direct sum of its parts of the degrees `k ≥ 1`. -/
theorem isInternal_degreePart (h : IsYFiltration T) : DirectSum.IsInternal (degreePart h) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun k => Submodule.disjoint_def.2 fun u hu hu' => ?_, top_le_iff.1 ?_⟩
  · obtain ⟨p, hp, hp'⟩ := exists_projection h k
    rw [← hp u hu]
    have hle : ⨆ j, ⨆ (_ : j ≠ k), degreePart h j ≤ LinearMap.ker p :=
      iSup₂_le fun j hj v hv => hp' j hj v hv
    exact hle hu'
  · rw [← span_rationalClass h, Submodule.span_le]
    rintro _ ⟨k, x, hx, rfl⟩
    exact le_iSup (degreePart h) k (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- **The source's definition**: `Gr^Y C ⊗ ℚ` is the sum of the `(C[k]/Y_{k+1}) ⊗ ℚ`, `k ≥ 1`, for
all models `π k : C[k] → A k` of the quotients `C[k]/Y_{k+1}` as abelian groups, and the class of
`x` is `{x} ⊗ 1` in its degree. -/
theorem exists_equiv_directSum (h : IsYFiltration T) {A : ℕ+ → Type*} [∀ k, AddCommGroup (A k)]
    (π : ∀ k : ℕ+, Cylinder g → A k)
    (hadd : ∀ k : ℕ+, ∀ x ∈ yTerm g k, ∀ y ∈ yTerm g k, π k (x * y) = π k x + π k y)
    (hπ : ∀ k : ℕ+, ∀ x ∈ yTerm g k, ∀ y ∈ yTerm g k,
      π k x = π k y ↔ YEquivalent ((k : ℕ) + 1) x y)
    (hsurj : ∀ (k : ℕ+) (a : A k), ∃ x ∈ yTerm g k, π k x = a) :
    ∃ e : RationalGr h ≃ₗ[ℚ] ⨁ k, ℚ ⊗[ℤ] A k, ∀ (k : ℕ+) x (hx : x ∈ yTerm g k),
      e (rationalClass h k x hx) = DirectSum.of (fun k => ℚ ⊗[ℤ] A k) k (1 ⊗ₜ π k x) :=
  exists_equiv_of_groups (r := YEquivalent (g := g)) (fun k x => π k x)
    (fun k a => (hsurj k a).elim fun x hx => ⟨⟨x, hx.1⟩, hx.2⟩) fun k x y z => by
      rw [← hadd k x x.2 y y.2, hπ k _ (gradedClass_mul h k x y x.2 y.2).1 z z.2]

/-- **The source's product**: Cheptea, Habiro and Massuyeau take the product of the spaces
`(C[k]/Y_{k+1}) ⊗ ℚ`.  In it `Gr^Y C ⊗ ℚ` is the subspace of the families with finitely many
entries, and the class of `x` is the family with the one entry `{x} ⊗ 1`, in its degree. -/
theorem exists_toProduct (h : IsYFiltration T) {A : ℕ+ → Type*} [∀ k, AddCommGroup (A k)]
    (π : ∀ k : ℕ+, Cylinder g → A k)
    (hadd : ∀ k : ℕ+, ∀ x ∈ yTerm g k, ∀ y ∈ yTerm g k, π k (x * y) = π k x + π k y)
    (hπ : ∀ k : ℕ+, ∀ x ∈ yTerm g k, ∀ y ∈ yTerm g k,
      π k x = π k y ↔ YEquivalent ((k : ℕ) + 1) x y)
    (hsurj : ∀ (k : ℕ+) (a : A k), ∃ x ∈ yTerm g k, π k x = a) :
    ∃ ι : RationalGr h →ₗ[ℚ] ∀ k, ℚ ⊗[ℤ] A k, Function.Injective ι ∧
      (∀ f, f ∈ Set.range ι ↔ {k | f k ≠ 0}.Finite) ∧
      ∀ (k : ℕ+) x (hx : x ∈ yTerm g k), ι (rationalClass h k x hx) = Pi.single k (1 ⊗ₜ π k x) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_directSum h π hadd hπ hsurj
  refine ⟨DirectSum.coeFnLinearMap ℚ ∘ₗ e.toLinearMap, DFunLike.coe_injective.comp e.injective,
    fun f => ⟨?_, fun hf => ?_⟩, fun k x hx => ?_⟩
  · rintro ⟨u, rfl⟩
    exact DFinsupp.finite_support (e u)
  · refine ⟨e.symm (DFinsupp.mk hf.toFinset fun k => f k), ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
    refine funext fun k => ?_
    change (DFinsupp.mk hf.toFinset fun k => f k : ∀ k, ℚ ⊗[ℤ] A k) k = f k
    by_cases hk : f k = 0 <;> simp [DFinsupp.mk_apply, hk]
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he k x hx]
    exact DFinsupp.single_eq_pi_single

/-- **The source's case**: in `Gr^Y C ⊗ ℚ` the classes of `x ∈ C[i]` and `y ∈ C[j]` bracket to the
class of any cylinder `c ∈ C[i+j]` with `c y x` `Y_{i+j+1}`-equivalent to `x y`. -/
theorem rationalBracket_rationalClass (h : IsYFiltration T) (i j : ℕ+) (x y c : Cylinder g)
    (hx : x ∈ yTerm g i) (hy : y ∈ yTerm g j) (hc : c ∈ yTerm g (i + j : ℕ+))
    (hcomm : YEquivalent (((i + j : ℕ+) : ℕ) + 1) (c * (y * x)) (x * y)) :
    rationalBracket h (rationalClass h i x hx) (rationalClass h j y hy) =
      rationalClass h (i + j) c hc :=
  (RationalPiece.existsUnique_bracket h.2).choose_spec.1 i j x y c hx hy hc hcomm

/-- Some cylinder `c` of `C[i+j]` is the commutator of `x` and `y` modulo `Y_{i+j+1}`. -/
theorem exists_commutator_mem (h : IsYFiltration T) {i j : ℕ+} {x y : Cylinder g}
    (hx : x ∈ yTerm g i) (hy : y ∈ yTerm g j) :
    ∃ c ∈ yTerm g (i + j : ℕ+),
      YEquivalent (((i + j : ℕ+) : ℕ) + 1) (c * (y * x)) (x * y) := by
  obtain ⟨c, hc, hcomm⟩ := exists_commutator ((h.2 i x 1).2 hx) ((h.2 j y 1).2 hy)
  exact ⟨c, (h.2 (i + j) c 1).1 hc, (h.2 (i + j + 1) _ _).1 hcomm⟩

/-- **The source's case**: the bracket is the only bilinear map that takes the classes of `x` and
`y` to the class of their commutator modulo `Y_{i+j+1}`. -/
theorem eq_rationalBracket (h : IsYFiltration T)
    (B : RationalGr h →ₗ[ℚ] RationalGr h →ₗ[ℚ] RationalGr h)
    (hB : ∀ (i j : ℕ+) x (hx : x ∈ yTerm g i) y (hy : y ∈ yTerm g j) c
      (hc : c ∈ yTerm g (i + j : ℕ+)),
      YEquivalent (((i + j : ℕ+) : ℕ) + 1) (c * (y * x)) (x * y) →
        B (rationalClass h i x hx) (rationalClass h j y hy) = rationalClass h (i + j) c hc) :
    B = rationalBracket h := by
  refine LinearMap.ext_on (span_rationalClass h) ?_
  rintro _ ⟨i, x, hx, rfl⟩
  refine LinearMap.ext_on (span_rationalClass h) ?_
  rintro _ ⟨j, y, hy, rfl⟩
  obtain ⟨c, hc, hcomm⟩ := exists_commutator_mem h hx hy
  rw [hB i j x hx y hy c hc hcomm, rationalBracket_rationalClass h i j x y c hx hy hc hcomm]

/-- **The source's case**: `rationalBracket` makes `Gr^Y C ⊗ ℚ` a Lie algebra. -/
theorem rationalBracket_isLie (h : IsYFiltration T) (u v w : RationalGr h) :
    rationalBracket h u u = 0 ∧
      rationalBracket h u (rationalBracket h v w) =
        rationalBracket h (rationalBracket h u v) w +
          rationalBracket h v (rationalBracket h u w) := by
  obtain ⟨e, -, hB⟩ := exists_lieEquiv h
  refine ⟨e.injective ?_, e.injective ?_⟩
  · rw [hB, lie_self, map_zero]
  · simp only [map_add, hB]
    exact leibniz_lie _ _ _

/-- **The source's completed Lie algebra**: `Gr^Y C ⊗ ℚ` is dense in the product of the spaces
`(C[k]/Y_{k+1}) ⊗ ℚ`, where the class of `x` is `{x} ⊗ 1`, and its bracket has exactly one bilinear
extension `B` to the product whose part of degree `n` depends on the parts of degree at most `n`
alone; `B` is a Lie bracket. -/
theorem exists_completion (h : IsYFiltration T) :
    ∃ ι : RationalGr h →ₗ[ℚ] ∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k),
      Function.Injective ι ∧
      (∀ (u : ∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k)) (n : ℕ+), ∃ a, ∀ k ≤ n, ι a k = u k) ∧
      (∀ k x hx, ι (rationalClass h k x hx) =
        Pi.single k (1 ⊗ₜ Additive.ofMul ⟨T.unitsMk k x, x, rfl, (h.2 k x 1).2 hx⟩)) ∧
      ∃ B : (∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k)) →ₗ[ℚ]
          (∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k)) →ₗ[ℚ]
            ∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k),
        (∀ B' : (∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k)) →ₗ[ℚ]
            (∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k)) →ₗ[ℚ]
              ∀ k : ℕ+, ℚ ⊗[ℤ] Additive (T.gradedPiece k), B' = B ↔
          (∀ a b, B' (ι a) (ι b) = ι (rationalBracket h a b)) ∧
          ∀ (n : ℕ+) u u' v v', (∀ k ≤ n, u k = u' k) → (∀ k ≤ n, v k = v' k) →
            B' u v n = B' u' v' n) ∧
        (∀ u, B u u = 0) ∧ ∀ u v w, B u (B v w) = B (B u v) w + B v (B u w) :=
  Checks.CylinderLieCompletion.exists_completion h

/-- **The source's map to the graded algebra.**  Let `u` be a homomorphism from the cylinders to an
algebra filtered by `F`, for example to their monoid algebra, that takes `Y_k`-equivalent cylinders
to elements congruent modulo `F k`.  Then `{x} ⊗ 1 ↦ {u x - 1}` is a linear map in each degree, and
it takes brackets to commutators. -/
theorem exists_toGradedAlgebra (h : IsYFiltration T) {B : Type*} [Ring B] [Algebra ℚ B]
    {F : ℕ → Submodule ℚ B} (hF : Antitone F) (hmul : ∀ i j, F i * F j ≤ F (i + j))
    (u : Cylinder g →* B) (hu : ∀ k x y, YEquivalent k x y → u x - u y ∈ F k) :
    ∃ φ : ∀ k : ℕ+, RationalGr h →ₗ[ℚ] F k ⧸ (F (k + 1)).submoduleOf (F k),
      (∀ (k : ℕ+) x (hx : x ∈ yTerm g k), ∃ hb : u x - 1 ∈ F k,
        φ k (rationalClass h k x hx) = Submodule.Quotient.mk ⟨_, hb⟩) ∧
      ∀ (i j : ℕ+) x (hx : x ∈ yTerm g i) y (hy : y ∈ yTerm g j),
        ∃ hb : (u x - 1) * (u y - 1) - (u y - 1) * (u x - 1) ∈ F (i + j : ℕ+),
          φ (i + j) (rationalBracket h (rationalClass h i x hx) (rationalClass h j y hy)) =
            Submodule.Quotient.mk ⟨_, hb⟩ := by
  classical
  have h1 : ∀ (k : ℕ+) x, x ∈ yTerm g k → u x - 1 ∈ F k := fun k x hx => by
    simpa only [map_one] using hu k x 1 hx
  have hM : ∀ {i j a b}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j) := fun ha hb =>
    hmul _ _ (Submodule.mul_mem_mul ha hb)
  choose φ hφ using fun k : ℕ+ => RationalPiece.exists_linearMap (r := YEquivalent (g := g))
    (V := F k ⧸ (F (k + 1)).submoduleOf (F k))
    (fun j x hx => if hj : j = k then Submodule.Quotient.mk ⟨u x - 1, hj ▸ h1 j x hx⟩ else 0)
    fun j x y z hx hy hz e => by
      by_cases hj : j = k
      · subst hj
        simp only [dif_pos, ← Submodule.Quotient.mk_add]
        refine (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_)
        convert sub_mem (hu _ _ _ e)
          (hF (Nat.add_le_add_left j.pos (j : ℕ)) (hM (h1 j x hx) (h1 j y hy))) using 1
        simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_add, map_mul]
        noncomm_ring
      · simp [hj]
  refine ⟨φ, fun k x hx => ⟨h1 k x hx, (hφ k k x hx).trans (dif_pos rfl)⟩,
    fun i j x hx y hy => ⟨sub_mem (hM (h1 i x hx) (h1 j y hy)) (by
      simpa only [PNat.add_coe, add_comm] using hM (h1 j y hy) (h1 i x hx)), ?_⟩⟩
  obtain ⟨c, hc, hcomm⟩ := exists_commutator_mem h hx hy
  rw [rationalBracket_rationalClass h i j x y c hx hy hc hcomm]
  refine ((hφ _ _ c hc).trans (dif_pos rfl)).trans
    ((Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_))
  have hyx : y * x ∈ yTerm g 1 := (h.2 1 _ 1).1 (by
    simpa using (T.rel 1).mul (T.rel_antitone j.pos ((h.2 j y 1).2 hy))
      (T.rel_antitone i.pos ((h.2 i x 1).2 hx)))
  convert sub_mem (hu _ _ _ hcomm) (hM (h1 _ c hc) (h1 1 _ hyx)) using 1
  simp only [Submodule.subtype_apply, Submodule.coe_sub, map_mul]
  noncomm_ring

/-- **The source's case**: the lowest terms of an invariant of homology cylinders that turns
stacking into a product are a homomorphism of Lie algebras.  The values are power series over an
algebra `B`, and the coefficient of degree `k` depends on the `Y_{k+1}`-equivalence class alone. -/
theorem exists_lowestTerm (h : IsYFiltration T) {B : Type*} [Ring B] [Algebra ℚ B]
    (u : Cylinder g →* PowerSeries B)
    (hu : ∀ k x y, YEquivalent (k + 1) x y → (u x).coeff k = (u y).coeff k) :
    ∃ φ : RationalGr h →ₗ[ℚ] Polynomial B,
      (∀ (k : ℕ+) x (hx : x ∈ yTerm g k),
        φ (rationalClass h k x hx) = Polynomial.monomial k ((u x).coeff k)) ∧
      ∀ a b, φ (rationalBracket h a b) = φ a * φ b - φ b * φ a := by
  have hlow : ∀ (k : ℕ+), ∀ x ∈ yTerm g k, ∀ j < (k : ℕ), (u x - 1).coeff j = 0 :=
    fun k x hx j hj => by
      rw [map_sub, hu j x 1 ((h.2 j.succPNat x 1).1 (T.rel_antitone hj ((h.2 k x 1).2 hx))),
        map_one, sub_self]
  obtain ⟨φ, hφ, -⟩ := existsUnique_linearMap h (V := Polynomial B)
    (fun k x => Polynomial.monomial k ((u x).coeff k))
    (fun k x hx y hy => by
      rw [map_mul, FurtherTheory.PowerSeries.coeff_mul_eq_add k.pos (hlow k x hx) (hlow k y hy),
        map_add])
    (fun k x hx y hy hxy => by rw [hu k x y hxy])
  refine ⟨φ, hφ, fun a b => ?_⟩
  suffices H : (rationalBracket h).compr₂ φ =
      (LinearMap.mul ℚ (Polynomial B) - (LinearMap.mul ℚ (Polynomial B)).flip).compl₁₂ φ φ from
    congrArg (fun f => f a b) H
  refine LinearMap.ext_on (span_rationalClass h) ?_
  rintro _ ⟨i, x, hx, rfl⟩
  refine LinearMap.ext_on (span_rationalClass h) ?_
  rintro _ ⟨j, y, hy, rfl⟩
  obtain ⟨c, hc, hcomm⟩ := exists_commutator_mem h hx hy
  change φ (rationalBracket h _ _) = φ _ * φ _ - φ _ * φ _
  rw [rationalBracket_rationalClass h i j x y c hx hy hc hcomm, hφ, hφ, hφ,
    Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, add_comm (j : ℕ),
    ← map_sub, PNat.add_coe, FurtherTheory.PowerSeries.coeff_eq_commutator i.pos j.pos
      (hlow i x hx) (hlow j y hy) (hlow _ c hc)]
  simpa only [map_mul, PNat.add_coe] using hu _ _ _ hcomm

/-- **The source's case**: the degrees add in the bracket. -/
theorem rationalBracket_mem_degreePart (h : IsYFiltration T) {i j : ℕ+} {u v : RationalGr h}
    (hu : u ∈ degreePart h i) (hv : v ∈ degreePart h j) :
    rationalBracket h u v ∈ degreePart h (i + j) := by
  suffices H : degreePart h i ≤ (degreePart h (i + j)).comap ((rationalBracket h).flip v) from H hu
  rw [degreePart, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  suffices H : degreePart h j ≤
      (degreePart h (i + j)).comap (rationalBracket h (rationalClass h i x hx)) from H hv
  rw [degreePart, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc, hcomm⟩ := exists_commutator_mem h hx hy
  exact Submodule.subset_span ⟨c, hc, rationalBracket_rationalClass h i j x y c hx hy hc hcomm⟩

/-- **The source's case**: the classes of `x ∈ C[i]` and `y ∈ C[j]` commute in `Gr^Y C ⊗ ℚ` exactly
when some power of `x` commutes with `y` modulo `Y_{i+j+1}`. -/
theorem rationalBracket_eq_zero_iff (h : IsYFiltration T) {i j : ℕ+} {x y : Cylinder g}
    (hx : x ∈ yTerm g i) (hy : y ∈ yTerm g j) :
    rationalBracket h (rationalClass h i x hx) (rationalClass h j y hy) = 0 ↔
      ∃ n : ℕ, n ≠ 0 ∧ YEquivalent (((i + j : ℕ+) : ℕ) + 1) (x ^ n * y) (y * x ^ n) := by
  obtain ⟨c, hc, hcomm⟩ := exists_commutator_mem h hx hy
  obtain ⟨h1, h0⟩ := rationalClass_one h (i + j)
  rw [rationalBracket_rationalClass h i j x y c hx hy hc hcomm, ← h0, rationalClass_eq_iff]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [one_pow]
  exact (h.2 (i + j + 1) _ _).symm.trans ((pow_commutator_iff ((h.2 i x 1).2 hx)
    ((h.2 (i + j) c 1).2 hc) ((h.2 (i + j + 1) _ _).2 hcomm) n).symm.trans (h.2 (i + j + 1) _ _))

/-- **The source's case**: from genus two on the Lie algebra is not abelian, `C[1]` being the whole
monoid. -/
theorem exists_rationalBracket_ne_zero (hg : 2 ≤ g) (h : IsYFiltration T)
    (h1 : ∀ x : Cylinder g, x ∈ yTerm g 1) :
    ∃ x y, rationalBracket h (rationalClass h 1 x (h1 x)) (rationalClass h 1 y (h1 y)) ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := exists_commutator_forall_pow_not_yEquivalent hg
  have hc : YEquivalent ((1 + 1 : ℕ+) : ℕ) ((⁅x, y⁆ : (Cylinder g)ˣ) : Cylinder g) 1 := by
    have h2 := (T.rel 2).mul (T.rel_mul_comm 0 0 (x : Cylinder g) y ((h.2 1 _ _).2 (h1 x))
      ((h.2 1 _ _).2 (h1 y))) ((T.rel 2).refl (↑x⁻¹ * ↑y⁻¹ : Cylinder g))
    refine (h.2 2 _ _).1 ?_
    simpa [commutatorElement_def, mul_assoc] using h2
  refine ⟨x, y, fun h0 => ?_⟩
  have e := rationalBracket_rationalClass h 1 1 x y _ (h1 x) (h1 y) hc ((h.2 3 _ _).1 (by
    rw [commutatorElement_def]
    simpa [mul_assoc] using (T.rel 3).refl (x * y : Cylinder g)))
  obtain ⟨h1', h0'⟩ := rationalClass_one h (1 + 1)
  obtain ⟨n, hn, he⟩ :=
    (rationalClass_eq_iff h (1 + 1) _ 1 hc h1').1 (e.symm.trans (h0.trans h0'.symm))
  rw [one_pow] at he
  exact hxy n hn 3 le_rfl he

end Cylinders

end FiniteTypeFoundations.CylinderLie.GradedSanity

end
