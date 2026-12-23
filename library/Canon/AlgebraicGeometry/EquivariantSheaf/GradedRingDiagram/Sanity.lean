/-
Tests for diagrams of graded rings of torus-stable affine charts.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram.Projections
import Canon.Lemmas.RingTheory.LaurentCoaction
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# Tests for diagrams of graded rings

The diagrams are the systems of rings graded by the weights.  The affine line on which the coordinate
has weight `d`, the line with its open orbit, the projective line with its two charts, the product with
the diagonal weights and its universal property, the origin as an equivariant morphism and a point that
is none, and the opens with weights of a point and of the projective line.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.RingDiagramSanity

open LaurentPolynomial LaurentCoaction TensorProduct Polynomial

/-! ### Gradings -/

section Gradings

variable {P : Type} [Preorder P]

/-- The functions on an open are the direct sum of the functions of each weight. -/
theorem isInternal_piece (W : GradedRingDiagram P) (U : P) :
    DirectSum.IsInternal (W.piece U) :=
  LaurentCoaction.isInternal_piece (W.isCoaction U)

/-- The weights of functions add under multiplication, and constants have the weight zero. -/
theorem gradedMonoid_piece (W : GradedRingDiagram P) (U : P) :
    SetLike.GradedMonoid (W.piece U) :=
  LaurentCoaction.gradedMonoid

/-- The coaction of a grading: a function of weight `d` is multiplied by `T ^ d`. -/
def gradingCoaction {A : Type} [CommRing A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A)
    [GradedAlgebra 𝒜] : A →ₐ[ℂ] A[T;T⁻¹] :=
  (DirectSum.toAlgebra ℂ (fun d => 𝒜 d)
    (fun d => (LinearMap.mulRight ℂ (T d : A[T;T⁻¹])).comp
      ((IsScalarTower.toAlgHom ℂ A A[T;T⁻¹]).toLinearMap.comp (𝒜 d).subtype))
    (by simp) fun {i j} a b => by
      show algebraMap A A[T;T⁻¹] (a.1 * b.1) * T (i + j) =
        algebraMap A A[T;T⁻¹] a.1 * T i * (algebraMap A A[T;T⁻¹] b.1 * T j)
      rw [map_mul, T_add]
      ring).comp (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom

theorem gradingCoaction_of_mem {A : Type} [CommRing A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A}
    [GradedAlgebra 𝒜] {d : ℤ} {f : A} (hf : f ∈ 𝒜 d) :
    gradingCoaction 𝒜 f = LaurentPolynomial.C f * T d := by
  rw [gradingCoaction, AlgHom.comp_apply]
  erw [DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem _ hf,
    DirectSum.toAlgebra_apply, DirectSum.toSemiring_of]
  rfl

/-- The component of weight `d` is the coefficient at `T ^ d`. -/
theorem coeff_gradingCoaction {A : Type} [CommRing A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A)
    [GradedAlgebra 𝒜] (f : A) (d : ℤ) :
    (gradingCoaction 𝒜 f).coeff d = DirectSum.decompose 𝒜 f d := by
  induction f using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous e f =>
    rw [gradingCoaction_of_mem f.2, coeff_C_mul_T, DirectSum.decompose_coe, DirectSum.coe_of_apply]
    simp only [eq_comm]
    split_ifs <;> rfl
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, DirectSum.decompose_add]
    rfl

/-- It is a coaction. -/
theorem isCoaction_gradingCoaction {A : Type} [CommRing A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A)
    [GradedAlgebra 𝒜] : IsCoaction (gradingCoaction 𝒜) := by
  refine ⟨fun f => ?_, fun f d => ?_⟩
  · induction f using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous f => rw [gradingCoaction_of_mem f.2, eval₂_C_mul_T]; simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
  · rw [coeff_gradingCoaction]
    exact gradingCoaction_of_mem (DirectSum.decompose 𝒜 f d).2

/-- Its pieces are those of the grading. -/
theorem piece_gradingCoaction {A : Type} [CommRing A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A)
    [GradedAlgebra 𝒜] (d : ℤ) : LaurentCoaction.piece (gradingCoaction 𝒜) d = 𝒜 d := by
  refine le_antisymm (fun f hf => ?_) fun f hf => gradingCoaction_of_mem hf
  have h := congrArg (fun g => g.coeff d) ((mem_piece _).1 hf)
  simp only [coeff_gradingCoaction, coeff_C_mul_T, if_true] at h
  exact h ▸ (DirectSum.decompose 𝒜 f d).2

variable {R : P → Type} [∀ U, CommRing (R U)] [∀ U, Algebra ℂ (R U)]

/-- **Graded rings with restrictions that keep the weights form a diagram.** -/
def ofGrading (𝒜 : ∀ U, ℤ → Submodule ℂ (R U)) [∀ U, GradedAlgebra (𝒜 U)]
    (res : ∀ {U V : P}, U ≤ V → R U →ₐ[ℂ] R V) (hself : ∀ U f, res (le_refl U) f = f)
    (htrans : ∀ {U V W : P} (h : U ≤ V) (h' : V ≤ W) f, res h' (res h f) = res (h.trans h') f)
    (hres : ∀ {U V : P} (h : U ≤ V) d, ∀ f ∈ 𝒜 U d, res h f ∈ 𝒜 V d) :
    GradedRingDiagram P where
  ring := R
  res := res
  res_self := hself
  res_trans := htrans
  coaction U := gradingCoaction (𝒜 U)
  isCoaction U := isCoaction_gradingCoaction (𝒜 U)
  res_equivariant {U V} h f := by
    induction f using DirectSum.Decomposition.inductionOn (𝒜 U) with
    | zero => simp
    | homogeneous f =>
      rw [gradingCoaction_of_mem f.2, gradingCoaction_of_mem (hres h _ _ f.2), eval₂_C_mul_T,
        coe_unitT_zpow]
      rfl
    | add f g hf hg => simp only [map_add, hf, hg]

/-- The functions of weight `d` are those of the grading. -/
theorem piece_ofGrading (𝒜 : ∀ U, ℤ → Submodule ℂ (R U)) [∀ U, GradedAlgebra (𝒜 U)]
    (res : ∀ {U V : P}, U ≤ V → R U →ₐ[ℂ] R V) (hself : ∀ U f, res (le_refl U) f = f)
    (htrans : ∀ {U V W : P} (h : U ≤ V) (h' : V ≤ W) f, res h' (res h f) = res (h.trans h') f)
    (hres : ∀ {U V : P} (h : U ≤ V) d, ∀ f ∈ 𝒜 U d, res h f ∈ 𝒜 V d) (U : P) (d : ℤ) :
    (ofGrading 𝒜 res hself htrans hres).piece U d = 𝒜 U d :=
  piece_gradingCoaction (𝒜 U) d

/-- **Every diagram is that of its graded rings.** -/
theorem ofGrading_piece (W : GradedRingDiagram P) [∀ U, GradedAlgebra (W.piece U)] :
    ofGrading W.piece W.res W.res_self W.res_trans (fun h _ _ hf => res_mem_piece h hf) = W := by
  have h : (fun U => gradingCoaction (W.piece U)) = W.coaction := funext fun U =>
    AlgHom.ext fun f => by
      induction f using DirectSum.Decomposition.inductionOn (W.piece U) with
      | zero => simp
      | homogeneous f => exact (gradingCoaction_of_mem f.2).trans ((mem_piece _).1 f.2).symm
      | add f g hf hg => rw [map_add, map_add, hf, hg]
  unfold ofGrading
  congr 1

/-- **Opens that contain each other have the same functions.** -/
theorem bijective_res (W : GradedRingDiagram P) {U V : P} (h : U ≤ V) (h' : V ≤ U) :
    Function.Bijective (W.res h) :=
  Function.bijective_iff_has_inverse.2 ⟨W.res h', fun f => (W.res_trans h h' f).trans
    (W.res_self U f), fun f => (W.res_trans h' h f).trans (W.res_self V f)⟩

/-- **Smaller opens are stable under the action**: with a function that vanishes on a smaller open
its components of each weight vanish there. -/
theorem res_coeff_eq_zero (W : GradedRingDiagram P) {U V : P} (h : U ≤ V) {f : W.ring U}
    (hf : W.res h f = 0) (d : ℤ) : W.res h ((W.coaction U f).coeff d) = 0 := by
  have h1 := congrArg (fun p => p.coeff d) (W.res_equivariant h f)
  rw [hf, map_zero] at h1
  exact (coeff_eval₂_C_comp (W.res h).toRingHom _ d).symm.trans h1.symm

end Gradings

/-! ### The affine line and a point -/

/-- The coaction on polynomials in which the variable has weight `d`. -/
def lineCoaction (d : ℤ) : ℂ[X] →ₐ[ℂ] (ℂ[X])[T;T⁻¹] :=
  Polynomial.aeval (LaurentPolynomial.C X * T d)

/-- It multiplies the `n`-th power by `T ^ (n d)`. -/
theorem lineCoaction_monomial (d : ℤ) (n : ℕ) (c : ℂ) :
    lineCoaction d (monomial n c) = LaurentPolynomial.C (monomial n c) * T (n * d) := by
  rw [lineCoaction, aeval_monomial, mul_pow, T_pow, ← map_pow, LaurentPolynomial.algebraMap_apply,
    ← mul_assoc, ← map_mul, Polynomial.algebraMap_eq, C_mul_X_pow_eq_monomial]

/-- It is a coaction. -/
theorem isCoaction_lineCoaction (d : ℤ) : IsCoaction (lineCoaction d) := by
  refine ⟨fun r => ?_, fun r e => ?_⟩
  · induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c => rw [lineCoaction_monomial, eval₂_C_mul_T]; simp
  · induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq, map_add,
        add_mul]
    | monomial n c =>
      rw [lineCoaction_monomial, coeff_C_mul_T]
      split_ifs with h
      · rw [lineCoaction_monomial, h]
      · simp

/-- The affine line with the coordinate of weight `d`. -/
def line (d : ℤ) : GradedRingDiagram PUnit where
  ring _ := ℂ[X]
  res _ := AlgHom.id ℂ ℂ[X]
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction _ := lineCoaction d
  isCoaction _ := isCoaction_lineCoaction d
  res_equivariant _ f := equivariant_of_coeff f
where
  /-- The identity is equivariant. -/
  equivariant_of_coeff (f : ℂ[X]) : lineCoaction d f =
      eval₂ (LaurentPolynomial.C.comp (AlgHom.id ℂ ℂ[X]).toRingHom) (unitT ℂ[X])
        (lineCoaction d f) := by
    refine LaurentPolynomial.ext fun e => ?_
    rw [coeff_eval₂_C_comp]
    rfl

/-- The weight spaces of the line. -/
theorem mem_piece_line {d e : ℤ} {f : ℂ[X]} :
    f ∈ (line d).piece PUnit.unit e ↔ lineCoaction d f = LaurentPolynomial.C f * T e :=
  Iff.rfl

/-- The weight spaces of a point. -/
theorem mem_piece_point_iff {e : ℤ} {r : ℂ} :
    r ∈ point.piece PUnit.unit e ↔
      Algebra.ofId ℂ ℂ[T;T⁻¹] r = LaurentPolynomial.C r * T e :=
  Iff.rfl

/-- The coordinate has the weight `d`, and not `-d`. -/
theorem X_mem_piece_line (d : ℤ) : (X : ℂ[X]) ∈ (line d).piece PUnit.unit d := by
  refine mem_piece_line.2 ?_
  simpa [monomial_one_one_eq_X] using lineCoaction_monomial d 1 1

/-- The coordinate has no other weight. -/
theorem X_notMem_piece_line {d e : ℤ} (h : e ≠ d) : (X : ℂ[X]) ∉ (line d).piece PUnit.unit e :=
  fun he => by
    have h1 := congrArg (fun f => f.coeff e) (mem_piece_line.1 (X_mem_piece_line d))
    have h2 := congrArg (fun f => f.coeff e) (mem_piece_line.1 he)
    simp only [coeff_C_mul_T, if_neg h] at h1
    simp only [coeff_C_mul_T] at h2
    exact X_ne_zero (h2.symm.trans h1)

/-- The weight `n` part of the line of weight one is spanned by the `n`-th power. -/
theorem piece_line_one (n : ℕ) (f : ℂ[X]) :
    f ∈ (line 1).piece PUnit.unit n ↔ ∃ c : ℂ, c • (X : ℂ[X]) ^ n = f := by
  refine ⟨fun hf => ?_, ?_⟩
  · have h := congrArg (fun g => g.coeff (n : ℤ)) (mem_piece_line.1 hf)
    simp only [coeff_C_mul_T, if_true] at h
    have key : ∀ g : ℂ[X], (lineCoaction 1 g).coeff (n : ℤ) = monomial n (g.coeff n) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add,
          map_add]
      | monomial m c =>
        rw [lineCoaction_monomial, coeff_C_mul_T, Polynomial.coeff_monomial]
        by_cases hm : m = n
        · subst hm; simp
        · rw [if_neg (by omega), if_neg hm, map_zero]
    exact ⟨f.coeff n, by
      refine Eq.trans ?_ h
      rw [key f, ← C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]⟩
  · rintro ⟨c, rfl⟩
    refine mem_piece_line.2 ?_
    rw [X_pow_eq_monomial, Polynomial.smul_monomial, lineCoaction_monomial, mul_one]

/-- The line of weight one has no functions of negative weight. -/
theorem piece_line_one_neg {e : ℤ} (he : e < 0) {f : ℂ[X]}
    (hf : f ∈ (line 1).piece PUnit.unit e) : f = 0 := by
  have h := congrArg (fun g => g.coeff e) (mem_piece_line.1 hf)
  simp only [coeff_C_mul_T, if_true] at h
  have key : ∀ g : ℂ[X], (lineCoaction 1 g).coeff e = 0 := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
    | monomial m c => rw [lineCoaction_monomial, coeff_C_mul_T, if_neg (by omega)]
  exact h.symm.trans (key f)

/-- A map of algebras which forgets the variable is no coaction: its components do not add up. -/
theorem not_isCoaction_constant :
    ¬IsCoaction (((Algebra.ofId ℂ (ℂ[X])[T;T⁻¹])).comp (Polynomial.aeval (0 : ℂ)) :
      ℂ[X] →ₐ[ℂ] (ℂ[X])[T;T⁻¹]) := fun h => by
  have h1 := h.1 X
  simp at h1
  exact X_ne_zero h1.symm

/-- A point has the scalars in weight zero. -/
theorem mem_piece_point (r : ℂ) : (r : ℂ) ∈ point.piece PUnit.unit 0 := by
  refine mem_piece_point_iff.2 ?_
  simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]

/-- A point has nothing in the other weights. -/
theorem piece_point_ne {e : ℤ} (he : e ≠ 0) {r : ℂ} (hr : r ∈ point.piece PUnit.unit e) :
    r = 0 := by
  have h : (Algebra.ofId ℂ ℂ[T;T⁻¹] r).coeff e = (LaurentPolynomial.C r * T e).coeff e :=
    congrArg (fun g => g.coeff e) (mem_piece_point_iff.1 hr)
  rw [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply, ← mul_one (LaurentPolynomial.C _),
    ← T_zero, coeff_C_mul_T, if_neg he, coeff_C_mul_T, if_pos rfl] at h
  simpa using h.symm

/-- A point has only the scalars as functions. -/
theorem algebraMap_point_surjective :
    Function.Surjective (algebraMap ℂ (point.ring PUnit.unit)) :=
  fun r => ⟨r, rfl⟩

/-- **The universal property of a point**: every diagram has exactly one equivariant morphism to
it. -/
theorem nonempty_unique_map_point {P : Type} [Preorder P] (W : GradedRingDiagram P) :
    Nonempty (Unique (Map W point)) := by
  refine ⟨⟨⟨{
    base _ := .unit
    base_monotone := monotone_const
    app U := Algebra.ofId ℂ (W.ring U)
    natural h := (W.res h).commutes
    equivariant U r := ((W.coaction U).commutes r).trans
      ((mapCoeff (Algebra.ofId ℂ (W.ring U))).commutes r).symm }⟩, fun φ => ?_⟩⟩
  obtain ⟨b, _, a, _, _⟩ := φ
  congr
  exact funext fun U => AlgHom.ext (a U).commutes

/-- On a product the weights add: `x ⊗ y` has weight `d + e`. -/
theorem tmul_mem_piece_prod (d e : ℤ) :
    ((line d).prod (line e)).coaction (.unit, .unit) ((X : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])) =
      LaurentPolynomial.C ((X : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])) * T (d + e) :=
  prodCoaction_tmul (X_mem_piece_line d) (X_mem_piece_line e)

/-- A product restricts factor by factor. -/
theorem res_prod {P Q : Type} [Preorder P] [Preorder Q] (W : GradedRingDiagram P)
    (Z : GradedRingDiagram Q) {U V : P × Q} (h : U ≤ V) (a : W.ring U.1) (b : Z.ring U.2) :
    (W.prod Z).res h (a ⊗ₜ b) = W.res h.1 a ⊗ₜ Z.res h.2 b :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- The opens of a product are ordered in both factors. -/
theorem fst_snd_lift {P Q : Type} [Preorder P] [Preorder Q] (W : GradedRingDiagram P)
    (Z : GradedRingDiagram Q) (U : P × Q) (a : W.ring U.1) (b : Z.ring U.2) :
    (Map.lift (Map.fst W Z) (Map.snd W Z)).app U (a ⊗ₜ b) = a ⊗ₜ b := by
  refine (Algebra.TensorProduct.lift_tmul ((Map.fst W Z).app U) ((Map.snd W Z).app U)
    (fun _ _ => Commute.all _ _) a b).trans ?_
  show (a ⊗ₜ[ℂ] (1 : Z.ring U.2)) * ((1 : W.ring U.1) ⊗ₜ[ℂ] b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

section Product

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R}

/-- A function `a ⊗ b` on a product pulls back to the product of the pullbacks. -/
theorem lift_app_tmul (φ : Map X Y) (ψ : Map X Z) (U : P) (a : Y.ring (φ.base U))
    (b : Z.ring (ψ.base U)) :
    (Map.lift φ ψ).app U (a ⊗ₜ[ℂ] b) = φ.app U a * ψ.app U b :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) a b

/-- **The universal property of the product**: an equivariant morphism into a product is a pair of
equivariant morphisms into the factors. -/
theorem existsUnique_map_prod (φ : Map X Y) (ψ : Map X Z) :
    ∃! θ : Map X (Y.prod Z), θ.comp (Map.fst Y Z) = φ ∧ θ.comp (Map.snd Y Z) = ψ := by
  have ext : ∀ {S : Type} [Preorder S] {W : GradedRingDiagram S} {α β : Map X W}
      (hb : α.base = β.base), (∀ U, HEq (α.app U) (β.app U)) → α = β := by
    intro S _ W α β hb ha
    obtain ⟨b, _, a, _, _⟩ := α
    obtain rfl := hb
    obtain rfl : a = β.app := funext fun U => eq_of_heq (ha U)
    rfl
  refine ⟨Map.lift φ ψ, ⟨ext rfl fun U => heq_of_eq (AlgHom.ext fun a => ?_),
    ext rfl fun U => heq_of_eq (AlgHom.ext fun b => ?_)⟩, ?_⟩
  · exact (lift_app_tmul φ ψ U a 1).trans (by rw [map_one, mul_one]; rfl)
  · exact (lift_app_tmul φ ψ U 1 b).trans (by rw [map_one, one_mul]; rfl)
  · rintro θ ⟨rfl, rfl⟩
    refine ext rfl fun U => heq_of_eq (Algebra.TensorProduct.ext' fun (a : Y.ring (θ.base U).1)
      (b : Z.ring (θ.base U).2) => ?_)
    have h : (a ⊗ₜ[ℂ] (1 : Z.ring (θ.base U).2)) * ((1 : Y.ring (θ.base U).1) ⊗ₜ[ℂ] b) =
        a ⊗ₜ[ℂ] b := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact (congrArg (θ.app U) h.symm).trans ((map_mul (θ.app U) _ _).trans
      (lift_app_tmul (θ.comp (Map.fst Y Z)) (θ.comp (Map.snd Y Z)) U a b).symm)

end Product

/-- **The diagonal is equivariant**: `x ↦ (x, x)` is a morphism from the line to its square. -/
theorem exists_diagonal (d : ℤ) : ∃ φ : Map (line d) ((line d).prod (line d)),
    φ.app PUnit.unit ((X : ℂ[X]) ⊗ₜ[ℂ] (X : ℂ[X])) = (X ^ 2 : ℂ[X]) :=
  ⟨Map.lift (Map.id _) (Map.id _), (lift_app_tmul (Map.id (line d)) (Map.id (line d)) PUnit.unit
    (X : ℂ[X]) (X : ℂ[X])).trans (sq (X : ℂ[X])).symm⟩

/-- The origin is an equivariant morphism from a point into the line. -/
def origin (d : ℤ) : Map point (line d) where
  base _ := PUnit.unit
  base_monotone := monotone_const
  app _ := Polynomial.aeval (0 : ℂ)
  natural _ _ := rfl
  equivariant U f := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      erw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hp hq
    | monomial n c =>
      show Algebra.ofId ℂ ℂ[T;T⁻¹] (Polynomial.aeval (0 : ℂ) (monomial n c)) = _
      erw [lineCoaction_monomial, eval₂_C_mul_T, coe_unitT_zpow]
      cases n with
      | zero =>
        simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]
        exact congrArg LaurentPolynomial.C (Polynomial.aeval_C (0 : ℂ) c).symm
      | succ n =>
        simp [aeval_monomial]
        have h : Polynomial.aeval (0 : ℂ) (monomial (n + 1) c) = 0 := by simp [aeval_monomial]
        exact ((congrArg (fun x : ℂ => (LaurentPolynomial.C x : ℂ[T;T⁻¹]) *
          (T ((↑n + 1) * d) : ℂ[T;T⁻¹])) h).trans (by simp only [map_zero]; exact zero_mul _)).symm

/-- Only a fixed point is the image of an equivariant morphism from a point: the coordinate pulls
back to zero unless its weight is zero. -/
theorem app_X_eq_zero {d : ℤ} (hd : d ≠ 0) (φ : Map point (line d)) :
    (φ.app PUnit.unit (X : ℂ[X]) : ℂ) = 0 :=
  piece_point_ne hd (φ.app_mem_piece (U := PUnit.unit) (X_mem_piece_line d))

/-- **The sites over a point are the integers**: there is one for each weight, also for those that no
function has. -/
theorem bijective_wt_point : Function.Bijective (Site.wt : point.Site → ℤ) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => congrArg (Site.mk PUnit.unit) h, fun d => ⟨⟨PUnit.unit, d⟩, rfl⟩⟩

/-- **Functions are sums of functions that sit at sites**: on every open, also on the intersections
of charts. -/
theorem iSup_piece_site {P : Type} [Preorder P] (W : GradedRingDiagram P) (U : P) :
    ⨆ A : {A : W.Site // A.pos = U}, W.piece U A.1.wt = ⊤ :=
  top_le_iff.1 ((isInternal_piece W U).submodule_iSup_eq_top.ge.trans (iSup_le fun d =>
    le_iSup (fun A : {A : W.Site // A.pos = U} => W.piece U A.1.wt) ⟨⟨U, d⟩, rfl⟩))

/-! ### The line and its open orbit -/

/-- The rings of the line and of its open orbit. -/
abbrev pairRing : Bool → Type
  | false => ℂ[X]
  | true => ℂ[T;T⁻¹]

instance : ∀ U, CommRing (pairRing U)
  | false => inferInstanceAs (CommRing ℂ[X])
  | true => inferInstanceAs (CommRing ℂ[T;T⁻¹])

instance : ∀ U, Algebra ℂ (pairRing U)
  | false => inferInstanceAs (Algebra ℂ ℂ[X])
  | true => inferInstanceAs (Algebra ℂ ℂ[T;T⁻¹])

/-- The coaction on Laurent polynomials in which the variable has weight one. -/
def orbitCoaction : ℂ[T;T⁻¹] →ₐ[ℂ] (ℂ[T;T⁻¹])[T;T⁻¹] :=
  AddMonoidAlgebra.lift ℂ (ℂ[T;T⁻¹])[T;T⁻¹] ℤ
    { toFun := fun n => LaurentPolynomial.C (T n.toAdd) * T n.toAdd
      map_one' := by simp
      map_mul' := fun m n => by
        simp only [toAdd_mul, T_add, map_mul]
        ring }

/-- It multiplies the `n`-th power by `T ^ n`. -/
theorem orbitCoaction_C_mul_T (c : ℂ) (n : ℤ) :
    orbitCoaction (LaurentPolynomial.C c * T n) =
      LaurentPolynomial.C (LaurentPolynomial.C c * T n) * T n := by
  rw [← single_eq_C_mul_T, orbitCoaction, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
    OneHom.coe_mk, toAdd_ofAdd, Algebra.smul_def, single_eq_C_mul_T, map_mul, ← mul_assoc,
    LaurentPolynomial.algebraMap_apply]
  rfl

/-- It is a coaction. -/
theorem isCoaction_orbitCoaction : IsCoaction orbitCoaction := by
  refine ⟨fun r => ?_, fun r e => ?_⟩
  · induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n c => rw [orbitCoaction_C_mul_T, eval₂_C_mul_T]; simp
  · induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq, map_add,
        add_mul]
    | C_mul_T n c =>
      rw [orbitCoaction_C_mul_T, coeff_C_mul_T]
      split_ifs with h
      · rw [orbitCoaction_C_mul_T, h]
      · simp

/-- The line and its open orbit, the orbit later in the order. -/
def linePair : GradedRingDiagram Bool where
  ring := pairRing
  res {U V} h := match U, V, h with
    | false, false, _ => AlgHom.id ℂ ℂ[X]
    | true, true, _ => AlgHom.id ℂ ℂ[T;T⁻¹]
    | false, true, _ => Polynomial.toLaurentAlg
    | true, false, h => absurd h (by decide)
  res_self U _ := by cases U <;> rfl
  res_trans {U V W} h h' f := by
    cases U <;> cases V <;> cases W <;> first | rfl | exact absurd h (by decide) |
      exact absurd h' (by decide)
  coaction := fun
    | false => lineCoaction 1
    | true => orbitCoaction
  isCoaction U := by
    cases U
    · exact isCoaction_lineCoaction 1
    · exact isCoaction_orbitCoaction
  res_equivariant {U V} h f := by
    cases U <;> cases V
    · refine LaurentPolynomial.ext fun e => ?_
      exact (coeff_eval₂_C_comp (AlgHom.id ℂ ℂ[X]).toRingHom (lineCoaction 1 f) e).symm
    · change orbitCoaction (Polynomial.toLaurentAlg f) =
        eval₂ (LaurentPolynomial.C.comp (Polynomial.toLaurentAlg (R := ℂ)).toRingHom)
          (unitT ℂ[T;T⁻¹]) (lineCoaction 1 f)
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n c =>
        rw [lineCoaction_monomial, eval₂_C_mul_T, coe_unitT_zpow, Polynomial.toLaurentAlg_apply,
          ← C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, orbitCoaction_C_mul_T,
          mul_one]
        simp
    · exact absurd h (by decide)
    · refine LaurentPolynomial.ext fun e => ?_
      exact (coeff_eval₂_C_comp (AlgHom.id ℂ ℂ[T;T⁻¹]).toRingHom (orbitCoaction f) e).symm

/-- The weight spaces of the orbit. -/
theorem mem_piece_orbit {e : ℤ} {f : ℂ[T;T⁻¹]} :
    f ∈ linePair.piece true e ↔ orbitCoaction f = LaurentPolynomial.C f * T e :=
  Iff.rfl

/-- On the orbit the inverse of the coordinate has weight `-1`. -/
theorem T_neg_one_mem_piece : (T (-1) : ℂ[T;T⁻¹]) ∈ linePair.piece true (-1) := by
  refine mem_piece_orbit.2 ?_
  simpa using orbitCoaction_C_mul_T 1 (-1)

/-- Restricted to the orbit the coordinate becomes a unit. -/
theorem isUnit_res_X : IsUnit (linePair.res (U := false) (V := true) (by decide) (X : ℂ[X]) :
    ℂ[T;T⁻¹]) := by
  show IsUnit (Polynomial.toLaurentAlg (X : ℂ[X]))
  rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
  exact isUnit_T 1

/-- Functions of negative weight occur. -/
theorem exists_negative_weight :
    ∃ (P : Type) (_ : Preorder P) (W : GradedRingDiagram P) (U : P) (f : W.ring U),
      f ∈ W.piece U (-1) ∧ f ≠ 0 :=
  ⟨Bool, inferInstance, linePair, true, (T (-1) : ℂ[T;T⁻¹]), T_neg_one_mem_piece,
    (isUnit_T (R := ℂ) (-1)).ne_zero⟩

/-- Pullbacks commute with restriction: a morphism from the line and its orbit to the line that
pulls the coordinate back to the coordinate on the line does so on the orbit. -/
theorem app_orbit_eq (φ : Map linePair (line 1))
    (hX : φ.app false (X : ℂ[X]) = (X : ℂ[X])) :
    φ.app true (X : ℂ[X]) = (T 1 : ℂ[T;T⁻¹]) := by
  have h : linePair.res (U := false) (V := true) (by decide) (φ.app false (X : ℂ[X])) =
      φ.app true (X : ℂ[X]) := φ.natural (U := false) (V := true) (by decide) (X : ℂ[X])
  rw [hX] at h
  refine h.symm.trans ?_
  show (Polynomial.toLaurentAlg (X : ℂ[X]) : ℂ[T;T⁻¹]) = T 1
  rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]

/-! ### The projective line -/

/-- The exponents of the Laurent polynomials that are functions on an intersection of charts of the
projective line: on the chart `0` none is negative, on the chart `1` none is positive. -/
def lineExponents (S : {s : Finset (Fin 2) // s.Nonempty}) : AddSubmonoid ℤ where
  carrier := {n | ((1 : Fin 2) ∉ S.1 → 0 ≤ n) ∧ ((0 : Fin 2) ∉ S.1 → n ≤ 0)}
  add_mem' h h' := ⟨fun hS => add_nonneg (h.1 hS) (h'.1 hS),
    fun hS => add_nonpos (h.2 hS) (h'.2 hS)⟩
  zero_mem' := ⟨fun _ => le_rfl, fun _ => le_rfl⟩

theorem monotone_lineExponents : Monotone lineExponents := fun _ _ hST _ hn =>
  ⟨fun h => hn.1 fun h' => h (hST h'), fun h => hn.2 fun h' => h (hST h')⟩

/-- The projective line with the charts around its two fixed points. -/
def projectiveLine : GradedRingDiagram {s : Finset (Fin 2) // s.Nonempty} :=
  ofGrading (R := fun S => AddMonoidAlgebra ℂ (lineExponents S))
    (fun S => AddMonoidAlgebra.gradeBy ℂ (lineExponents S).subtype)
    (fun h => AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (AddSubmonoid.inclusion (monotone_lineExponents h)))
    (fun S f => by
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, hp, hq]
      | single n c => simp; rfl)
    (fun h h' f => by
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | single n c => simp; rfl)
    (fun h d f hf n hn => by
      classical
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hn)
      exact hf m hm)

/-- The chart around the fixed point `i`. -/
abbrev chart (i : Fin 2) : {s : Finset (Fin 2) // s.Nonempty} := ⟨{i}, Finset.singleton_nonempty i⟩

/-- The intersection of the two charts. -/
abbrev overlap : {s : Finset (Fin 2) // s.Nonempty} := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem chart_le_overlap (i : Fin 2) : chart i ≤ overlap := Finset.subset_univ {i}

/-- Restriction to the overlap keeps the coefficients. -/
theorem coeff_res_overlap (i : Fin 2) (f : projectiveLine.ring (chart i))
    (n : lineExponents (chart i)) :
    AddMonoidAlgebra.coeff (projectiveLine.res (chart_le_overlap i) f)
      (AddSubmonoid.inclusion (monotone_lineExponents (chart_le_overlap i)) n) =
        AddMonoidAlgebra.coeff f n :=
  Finsupp.mapDomain_apply (AddSubmonoid.inclusion_injective _) _ _

/-- **The only functions on the whole projective line are the constants.** -/
theorem exists_eq_algebraMap (f : projectiveLine.ring (chart 0)) (g : projectiveLine.ring (chart 1))
    (h : projectiveLine.res (chart_le_overlap 0) f = projectiveLine.res (chart_le_overlap 1) g) :
    ∃ c : ℂ, f = algebraMap ℂ _ c := by
  refine ⟨AddMonoidAlgebra.coeff f 0, AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)⟩
  have hn : (AddMonoidAlgebra.coeff f) n ≠ 0 → n = 0 := fun hn => by
    rw [← coeff_res_overlap 0 f n, h] at hn
    classical
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hn))
    have h1 : (m : ℤ) = n := congrArg Subtype.val hm
    have h2 := m.2.2 (by decide)
    have h3 := n.2.1 (by decide)
    exact Subtype.ext (by show (n : ℤ) = 0; omega)
  show _ = AddMonoidAlgebra.coeff (AddMonoidAlgebra.single (0 : lineExponents (chart 0)) _) n
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h0
  · rw [h0]; rfl
  · by_contra h1
    exact h0 (hn h1).symm

/-- A monomial has the weight that is its exponent. -/
theorem single_mem_piece {S : {s : Finset (Fin 2) // s.Nonempty}} (n : lineExponents S) (c : ℂ) :
    (AddMonoidAlgebra.single n c : AddMonoidAlgebra ℂ (lineExponents S)) ∈
      projectiveLine.piece S (n : ℤ) :=
  (piece_gradingCoaction (AddMonoidAlgebra.gradeBy ℂ (lineExponents S).subtype) n).ge
    (AddMonoidAlgebra.single_mem_gradeBy _ n c)

/-- **The functions at the sites of the projective line**: on the chart `0` there are some of each
weight that is not negative, on the chart `1` of each that is not positive, and on the overlap of
each weight. -/
theorem exists_function_iff (A : projectiveLine.Site) :
    (∃ f ∈ projectiveLine.piece A.pos A.wt, f ≠ 0) ↔
      ((1 : Fin 2) ∉ A.pos.1 → 0 ≤ A.wt) ∧ ((0 : Fin 2) ∉ A.pos.1 → A.wt ≤ 0) := by
  constructor
  · rintro ⟨f, hf, h0⟩
    have hf' : f ∈ AddMonoidAlgebra.gradeBy ℂ (lineExponents A.pos).subtype A.wt :=
      (piece_gradingCoaction (AddMonoidAlgebra.gradeBy ℂ (lineExponents A.pos).subtype) A.wt).le hf
    obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 fun h => h0 (AddMonoidAlgebra.ext h)
    have h := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).1 hf' (Finsupp.mem_support_iff.2 hn)
    exact h ▸ n.2
  · intro h
    exact ⟨_, single_mem_piece ⟨A.wt, h⟩ 1, AddMonoidAlgebra.single_ne_zero.2 one_ne_zero⟩

/-- **The coordinates of the charts are inverse to each other**, and their weights are `1` and `-1`.
-/
theorem exists_coordinates : ∃ (x : projectiveLine.ring (chart 0))
    (y : projectiveLine.ring (chart 1)),
    x ∈ projectiveLine.piece (chart 0) 1 ∧ y ∈ projectiveLine.piece (chart 1) (-1) ∧
      projectiveLine.res (chart_le_overlap 0) x * projectiveLine.res (chart_le_overlap 1) y = 1 := by
  let m : lineExponents (chart 0) := ⟨1, fun _ => zero_le_one, fun h => absurd h (by simp)⟩
  let n : lineExponents (chart 1) := ⟨-1, fun h => absurd h (by simp), fun _ => by decide⟩
  refine ⟨_, _, single_mem_piece m 1, single_mem_piece n 1, ?_⟩
  refine (congrArg₂ (· * ·) (AddMonoidAlgebra.mapDomain_single ..)
    (AddMonoidAlgebra.mapDomain_single ..)).trans ?_
  exact (AddMonoidAlgebra.single_mul_single ..).trans (by rw [mul_one]; rfl)

end AlgebraicGeometry.GradedRingDiagram.RingDiagramSanity

end
