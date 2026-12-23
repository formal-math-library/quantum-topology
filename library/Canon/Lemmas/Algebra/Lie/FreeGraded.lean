import Canon.Algebra.Lie.FreeGraded
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Lemmas on the grading of a free Lie algebra

The homogeneous parts `FreeLieAlgebra.gradedPart R X n` of the free Lie algebra: the bracket adds
degrees, the parts span, and the map to the noncommutative polynomials respects degrees. The
main result is the Dynkin–Specht–Wever identity `FreeLieAlgebra.dynkin_toFreeAlgebra_of_mem`:
the right-normed bracketing `x₁ ⋯ xₙ ↦ ⁅x₁, ⁅x₂, … ⁅xₙ₋₁, xₙ⁆⁆⁆` of the noncommutative polynomial
of a Lie element of degree `n` is `n` times that element. Over a field of characteristic zero
it follows that the map to the noncommutative polynomials is injective and that the free Lie
algebra is the direct sum of its homogeneous parts.
-/

namespace FreeAlgebra

variable {K : Type*} [CommSemiring K] {X : Type*}

/-- A noncommutative polynomial that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_gradedPart_of_mem_gradedPart {d e : ℕ} (hde : d ≠ e) {a : FreeAlgebra K X}
    (hd : a ∈ gradedPart K X d) (he : a ∈ gradedPart K X e) : a = 0 := by
  apply (basisFreeMonoid K X).repr.injective
  ext w
  rw [map_zero, Finsupp.zero_apply]
  by_cases hw : w.length = d
  · exact repr_eq_zero_of_mem_gradedPart he (hw.trans_ne hde)
  · exact repr_eq_zero_of_mem_gradedPart hd hw

/-- The homogeneous parts of the noncommutative polynomials are independent. -/
theorem iSupIndep_gradedPart : iSupIndep (gradedPart K X) := by
  intro d
  rw [Submodule.disjoint_def]
  intro a ha ha'
  have h : ⨆ e, ⨆ (_ : e ≠ d), gradedPart K X e ≤
      ⨅ w : {w : FreeMonoid X // w.length = d},
        LinearMap.ker ((basisFreeMonoid K X).coord w.1) := by
    refine iSup₂_le fun e he => le_iInf fun w b hb => ?_
    exact repr_eq_zero_of_mem_gradedPart hb (w.2.trans_ne he.symm)
  apply (basisFreeMonoid K X).repr.injective
  ext w
  rw [map_zero, Finsupp.zero_apply]
  by_cases hw : w.length = d
  · exact (Submodule.mem_iInf _).mp (h ha') ⟨w, hw⟩
  · exact repr_eq_zero_of_mem_gradedPart ha hw

end FreeAlgebra

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-! ### Monomials and homogeneous parts -/

/-- The Lie monomial of a single generator is that generator. -/
theorem monomial_of (x : X) : monomial R X (FreeMagma.of x) = of R x := rfl

/-- The Lie monomial of a product of two bracketing patterns is the bracket of their
monomials. -/
theorem monomial_mul (a b : FreeMagma X) :
    monomial R X (a * b) = ⁅monomial R X a, monomial R X b⁆ := rfl

/-- A Lie monomial is homogeneous of degree the number of its letters. -/
theorem monomial_mem_gradedPart (m : FreeMagma X) : monomial R X m ∈ gradedPart R X m.length :=
  Submodule.subset_span ⟨m, rfl, rfl⟩

/-- A generator is homogeneous of degree one. -/
theorem of_mem_gradedPart_one (x : X) : of R x ∈ gradedPart R X 1 :=
  monomial_mem_gradedPart (R := R) (FreeMagma.of x)

/-- The bracket of homogeneous elements of degrees `p` and `q` is homogeneous of degree
`p + q`. -/
theorem lie_mem_gradedPart {p q : ℕ} {a b : FreeLieAlgebra R X} (ha : a ∈ gradedPart R X p)
    (hb : b ∈ gradedPart R X q) : ⁅a, b⁆ ∈ gradedPart R X (p + q) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m, hm, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨m', hm', rfl⟩ := hb
      rw [← monomial_mul]
      refine Submodule.subset_span ⟨m * m', ?_, rfl⟩
      change (m * m').length = p + q
      rw [show (m * m').length = m.length + m'.length from rfl, show m.length = p from hm,
        show m'.length = q from hm']
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx

/-- There are no Lie monomials of degree zero: the homogeneous part of degree zero vanishes. -/
theorem gradedPart_zero : gradedPart R X 0 = ⊥ := by
  rw [gradedPart, Submodule.span_eq_bot]
  rintro _ ⟨m, hm, rfl⟩
  exact absurd hm (FreeMagma.length_pos m).ne'

/-- The homogeneous part of degree one is spanned by the generators. -/
theorem gradedPart_one : gradedPart R X 1 = Submodule.span R (Set.range (of R)) := by
  rw [gradedPart]
  congr 1
  ext a
  constructor
  · rintro ⟨m, hm, rfl⟩
    induction m with
    | ih1 x => exact ⟨x, rfl⟩
    | ih2 a b _ _ =>
      have h : a.length + b.length = 1 := hm
      have ha := FreeMagma.length_pos a
      have hb := FreeMagma.length_pos b
      omega
  · rintro ⟨x, rfl⟩
    exact ⟨FreeMagma.of x, rfl, rfl⟩

/-- The class of a bracketing pattern, as a basis vector of the free nonassociative algebra, in
the free Lie algebra is its Lie monomial. -/
theorem mk_single_one (m : FreeMagma X) :
    (Quot.mk (Rel R X) (MonoidAlgebra.single m (1 : R)) : FreeLieAlgebra R X) = monomial R X m := by
  induction m with
  | ih1 x => rfl
  | ih2 a b ha hb =>
    rw [monomial_mul, ← ha, ← hb]
    change Quot.mk (Rel R X) _ =
      Quot.mk (Rel R X) (MonoidAlgebra.single a (1 : R) * MonoidAlgebra.single b (1 : R))
    rw [MonoidAlgebra.single_mul_single, one_mul]

/-- The homogeneous parts span the free Lie algebra: every element is a linear combination of
Lie monomials. -/
theorem iSup_gradedPart : ⨆ n, gradedPart R X n = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a⟩ -
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single m r =>
    have h : (Quot.mk (Rel R X) (MonoidAlgebra.single m r) : FreeLieAlgebra R X) =
        r • monomial R X m := by
      rw [← mk_single_one]
      change Quot.mk (Rel R X) _ = Quot.mk (Rel R X) (r • MonoidAlgebra.single m (1 : R))
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ r
      (Submodule.mem_iSup_of_mem m.length (monomial_mem_gradedPart m))

/-! ### Left-normed brackets -/

variable (R X) in
/-- The span of the left-normed brackets `⁅⁅⋯⁅x₀, x₁⁆, ⋯⁆, xₙ⁆` of `n + 1` generators. -/
noncomputable def leftNormed : ℕ → Submodule R (FreeLieAlgebra R X)
  | 0 => Submodule.span R (Set.range (of R))
  | n + 1 => Submodule.span R
      ((fun p : FreeLieAlgebra R X × X => ⁅p.1, of R p.2⁆) '' {p | p.1 ∈ leftNormed n})

/-- The bracket of a left-normed element with a generator is left-normed. -/
theorem lie_of_mem_leftNormed {n : ℕ} {a : FreeLieAlgebra R X} (ha : a ∈ leftNormed R X n)
    (x : X) : ⁅a, of R x⁆ ∈ leftNormed R X (n + 1) :=
  Submodule.subset_span ⟨(a, x), ha, rfl⟩

/-- The bracket of left-normed elements with `p + 1` and `q + 1` letters is a combination of
left-normed brackets with `p + q + 2` letters. -/
theorem lie_mem_leftNormed {p q : ℕ} {a b : FreeLieAlgebra R X} (ha : a ∈ leftNormed R X p)
    (hb : b ∈ leftNormed R X q) : ⁅a, b⁆ ∈ leftNormed R X (p + q + 1) := by
  induction q generalizing p a b with
  | zero =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨x, rfl⟩ := hb
      exact lie_of_mem_leftNormed ha x
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx
  | succ q ih =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨t, x⟩, ht, rfl⟩ := hb
      have ht' : t ∈ leftNormed R X q := ht
      change ⁅a, ⁅t, of R x⁆⁆ ∈ _
      rw [leibniz_lie]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := lie_of_mem_leftNormed (ih ha ht') x
        rwa [show p + q + 1 + 1 = p + (q + 1) + 1 by omega] at h1
      · have h2 := ih (lie_of_mem_leftNormed ha x) ht'
        rw [show p + 1 + q + 1 = p + (q + 1) + 1 by omega] at h2
        rw [← lie_skew t ⁅a, of R x⁆]
        exact Submodule.neg_mem _ h2
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx

/-- A Lie monomial with `n + 1` letters is a combination of left-normed brackets. -/
theorem monomial_mem_leftNormed (m : FreeMagma X) :
    monomial R X m ∈ leftNormed R X (m.length - 1) := by
  induction m with
  | ih1 x => exact Submodule.subset_span ⟨x, rfl⟩
  | ih2 a b ha hb =>
    have h := lie_mem_leftNormed ha hb
    have hl : (a * b).length = a.length + b.length := rfl
    have h1 := FreeMagma.length_pos a
    have h2 := FreeMagma.length_pos b
    rwa [show a.length - 1 + (b.length - 1) + 1 = (a * b).length - 1 by omega] at h

/-- The homogeneous part of degree `n + 1` is spanned by the left-normed brackets of `n + 1`
generators. -/
theorem gradedPart_succ_eq_leftNormed (n : ℕ) : gradedPart R X (n + 1) = leftNormed R X n := by
  apply le_antisymm
  · rw [gradedPart, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have h := monomial_mem_leftNormed (R := R) m
    rwa [show m.length = n + 1 from hm] at h
  · induction n with
    | zero => rw [gradedPart_one]; exact le_rfl
    | succ n ih =>
      rw [leftNormed, Submodule.span_le]
      rintro _ ⟨⟨t, x⟩, ht, rfl⟩
      exact lie_mem_gradedPart (ih ht) (of_mem_gradedPart_one x)

/-! ### The map to the noncommutative polynomials -/

attribute [local instance] LieRing.ofAssociativeRing

/-- The map to the noncommutative polynomials sends a generator to its variable. -/
theorem toFreeAlgebra_of (x : X) : toFreeAlgebra R X (of R x) = FreeAlgebra.ι R x := by
  rw [toFreeAlgebra, lift_of_apply]

/-- The map to the noncommutative polynomials sends a bracket to the commutator. -/
theorem toFreeAlgebra_lie (u v : FreeLieAlgebra R X) :
    toFreeAlgebra R X ⁅u, v⁆ =
      toFreeAlgebra R X u * toFreeAlgebra R X v - toFreeAlgebra R X v * toFreeAlgebra R X u := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- The noncommutative polynomial of a Lie monomial with `n` letters is homogeneous of
degree `n`. -/
theorem toFreeAlgebra_monomial_mem_gradedPart (m : FreeMagma X) :
    toFreeAlgebra R X (monomial R X m) ∈ FreeAlgebra.gradedPart R X m.length := by
  induction m with
  | ih1 x =>
    rw [monomial_of, toFreeAlgebra_of, FreeAlgebra.gradedPart]
    change _ ∈ _ ^ 1
    rw [pow_one]
    exact Submodule.subset_span ⟨x, rfl⟩
  | ih2 a b ha hb =>
    rw [monomial_mul, toFreeAlgebra_lie]
    refine Submodule.sub_mem _ (SetLike.mul_mem_graded ha hb) ?_
    have h := SetLike.mul_mem_graded hb ha
    rwa [add_comm] at h

/-- The noncommutative polynomial of a homogeneous Lie element of degree `n` is homogeneous of
degree `n`. -/
theorem toFreeAlgebra_mem_gradedPart {n : ℕ} {ℓ : FreeLieAlgebra R X} (hℓ : ℓ ∈ gradedPart R X n) :
    toFreeAlgebra R X ℓ ∈ FreeAlgebra.gradedPart R X n := by
  induction hℓ using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m, hm, rfl⟩ := ha
    have hm' : m.length = n := hm
    subst hm'
    exact toFreeAlgebra_monomial_mem_gradedPart m
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- A generator of the free Lie algebra is not zero. -/
theorem of_ne_zero [Nontrivial R] (x : X) : of R x ≠ 0 := by
  intro h
  have h1 := congrArg (toFreeAlgebra R X) h
  rw [toFreeAlgebra_of, map_zero] at h1
  exact FreeAlgebra.ι_ne_zero x h1

/-- The product of the variables of two distinct generators differs from the product in the
other order. -/
theorem _root_.FreeAlgebra.ι_mul_ι_ne_ι_mul_ι [Nontrivial R] {x y : X} (hxy : x ≠ y) :
    FreeAlgebra.ι R x * FreeAlgebra.ι R y ≠ FreeAlgebra.ι R y * FreeAlgebra.ι R x := by
  intro h
  have hx : FreeAlgebra.ι R x = FreeAlgebra.basisFreeMonoid R X (FreeMonoid.of x) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  have hy : FreeAlgebra.ι R y = FreeAlgebra.basisFreeMonoid R X (FreeMonoid.of y) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  rw [hx, hy, FreeAlgebra.basisFreeMonoid_mul, FreeAlgebra.basisFreeMonoid_mul] at h
  have h2 := congrArg FreeMonoid.toList ((FreeAlgebra.basisFreeMonoid R X).injective h)
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_of]
    at h2
  exact hxy (List.cons.inj h2).1

/-- The bracket of two distinct generators of the free Lie algebra is not zero. -/
theorem lie_of_of_ne_zero [Nontrivial R] {x y : X} (hxy : x ≠ y) : ⁅of R x, of R y⁆ ≠ 0 := by
  intro h
  have h1 := congrArg (toFreeAlgebra R X) h
  rw [toFreeAlgebra_lie, toFreeAlgebra_of, toFreeAlgebra_of, map_zero, sub_eq_zero] at h1
  exact FreeAlgebra.ι_mul_ι_ne_ι_mul_ι hxy h1

/-- The generators of the free Lie algebra are linearly independent. -/
theorem linearIndependent_of [Nontrivial R] :
    LinearIndependent R (of R : X → FreeLieAlgebra R X) := by
  have h : LinearIndependent R
      ((toFreeAlgebra R X : FreeLieAlgebra R X →ₗ[R] FreeAlgebra R X) ∘ of R) := by
    have e : ((toFreeAlgebra R X : FreeLieAlgebra R X →ₗ[R] FreeAlgebra R X) ∘ of R) =
        FreeAlgebra.basisFreeMonoid R X ∘ FreeMonoid.of := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, FreeAlgebra.basisFreeMonoid_apply,
        FreeMonoid.lift_eval_of]
      exact toFreeAlgebra_of x
    rw [e]
    exact (FreeAlgebra.basisFreeMonoid R X).linearIndependent.comp _ FreeMonoid.of_injective
  exact LinearIndependent.of_comp _ h

/-- A bracketing pattern with two letters is a product of two generators. -/
theorem _root_.FreeMagma.eq_of_mul_of_of_length_eq_two {m : FreeMagma X} (hm : m.length = 2) :
    ∃ x y, m = FreeMagma.of x * FreeMagma.of y := by
  induction m with
  | ih1 x => exact absurd (show (1 : ℕ) = 2 from hm) (by decide)
  | ih2 a b _ _ =>
    have h : a.length + b.length = 2 := hm
    have ha := FreeMagma.length_pos a
    have hb := FreeMagma.length_pos b
    have ha1 : a.length = 1 := by omega
    have hb1 : b.length = 1 := by omega
    have key : ∀ c : FreeMagma X, c.length = 1 → ∃ x, c = FreeMagma.of x := by
      intro c hc
      induction c with
      | ih1 x => exact ⟨x, rfl⟩
      | ih2 c d _ _ =>
        have h' : c.length + d.length = 1 := hc
        have hc' := FreeMagma.length_pos c
        have hd' := FreeMagma.length_pos d
        omega
    obtain ⟨x, rfl⟩ := key a ha1
    obtain ⟨y, rfl⟩ := key b hb1
    exact ⟨x, y, rfl⟩

/-- The homogeneous part of degree two is spanned by the brackets of two generators. -/
theorem gradedPart_two :
    gradedPart R X 2 = Submodule.span R (Set.range fun p : X × X => ⁅of R p.1, of R p.2⁆) := by
  rw [gradedPart]
  congr 1
  ext a
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨x, y, rfl⟩ := FreeMagma.eq_of_mul_of_of_length_eq_two hm
    exact ⟨(x, y), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨FreeMagma.of p.1 * FreeMagma.of p.2, rfl, rfl⟩

section Field

/-! ### Dimensions in low degrees -/

variable {K : Type*} [Field K]

/-- For finitely many generators the dimension of the part of degree one is their number. -/
theorem finrank_gradedPart_one [Fintype X] :
    Module.finrank K (gradedPart K X 1) = Fintype.card X := by
  rw [gradedPart_one]
  exact finrank_span_eq_card linearIndependent_of

/-- For two generators the part of degree two is spanned by their bracket. -/
theorem gradedPart_two_fin_two :
    gradedPart K (Fin 2) 2 = Submodule.span K {⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆} := by
  rw [gradedPart_two]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have h10 : ⁅of K (1 : Fin 2), of K (0 : Fin 2)⁆ = -⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆ :=
      (lie_skew _ _).symm
    fin_cases i <;> fin_cases j
    · simp
    · exact Submodule.subset_span rfl
    · change ⁅of K (1 : Fin 2), of K (0 : Fin 2)⁆ ∈ _
      rw [h10]
      exact Submodule.neg_mem _ (Submodule.subset_span rfl)
    · simp
  · rw [Submodule.span_le]
    rintro _ rfl
    exact Submodule.subset_span ⟨(0, 1), rfl⟩

/-- For two generators the part of degree two has dimension one. -/
theorem finrank_gradedPart_two_fin_two : Module.finrank K (gradedPart K (Fin 2) 2) = 1 := by
  rw [gradedPart_two_fin_two]
  exact finrank_span_singleton (lie_of_of_ne_zero (by decide))

/-- For two generators `x`, `y` the part of degree three is spanned by `⁅⁅x, y⁆, x⁆` and
`⁅⁅x, y⁆, y⁆`. -/
theorem gradedPart_three_fin_two :
    gradedPart K (Fin 2) 3 = Submodule.span K (Set.range
      ![⁅⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, of K (0 : Fin 2)⁆,
        ⁅⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, of K (1 : Fin 2)⁆]) := by
  rw [gradedPart_succ_eq_leftNormed, leftNormed, ← gradedPart_succ_eq_leftNormed,
    gradedPart_two_fin_two]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨t, x⟩, ht, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ht
    change ⁅r • ⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, of K x⁆ ∈ _
    rw [smul_lie]
    refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨(⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, i),
      Submodule.mem_span_singleton_self _, ?_⟩
    fin_cases i <;> rfl

/-- The word of three variables, as a basis vector of the noncommutative polynomials. -/
theorem _root_.FreeAlgebra.ι_mul_ι_mul_ι_eq {X : Type*} (a b c : X) :
    FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c =
      FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList [a, b, c]) := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
  simp [mul_assoc]

/-- For two generators `x`, `y` the elements `⁅⁅x, y⁆, x⁆` and `⁅⁅x, y⁆, y⁆` are linearly
independent. -/
theorem linearIndependent_lie_lie_fin_two :
    LinearIndependent K ![⁅⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, of K (0 : Fin 2)⁆,
      ⁅⁅of K (0 : Fin 2), of K (1 : Fin 2)⁆, of K (1 : Fin 2)⁆] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h1 := congrArg (toFreeAlgebra K (Fin 2)) h
  simp only [map_add, map_smul, toFreeAlgebra_lie, toFreeAlgebra_of, map_zero, sub_mul, mul_sub,
    ← mul_assoc, FreeAlgebra.ι_mul_ι_mul_ι_eq] at h1
  have h2 := fun w => congrArg (fun t => (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr t w) h1
  classical
  simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, map_zero, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, Finsupp.single_apply] at h2
  have ha := h2 (FreeMonoid.ofList [0, 0, 1])
  have hb := h2 (FreeMonoid.ofList [0, 1, 1])
  simp only [FreeMonoid.ofList.injective.eq_iff] at ha hb
  simp at ha hb
  exact ⟨ha, hb⟩

/-- For two generators the part of degree three has dimension two. -/
theorem finrank_gradedPart_three_fin_two : Module.finrank K (gradedPart K (Fin 2) 3) = 2 := by
  rw [gradedPart_three_fin_two, finrank_span_eq_card linearIndependent_lie_lie_fin_two,
    Fintype.card_fin]

end Field


/-! ### The Dynkin–Specht–Wever identity -/

variable (R X)

/-- The action of the noncommutative polynomials on the free Lie algebra in which the variable
of a generator `x` acts by `⁅x, ·⁆`. -/
noncomputable def adjointRep : FreeAlgebra R X →ₐ[R] Module.End R (FreeLieAlgebra R X) :=
  FreeAlgebra.lift R fun x => LieAlgebra.ad R (FreeLieAlgebra R X) (of R x)

/-- The action of the noncommutative polynomials on pairs of a Lie element and a scalar in which
the variable of a generator `x` sends `(ℓ, c)` to `(⁅x, ℓ⁆ + c • x, 0)`. -/
noncomputable def dynkinAux :
    FreeAlgebra R X →ₐ[R] Module.End R (FreeLieAlgebra R X × R) :=
  FreeAlgebra.lift R fun x =>
    (((LieAlgebra.ad R (FreeLieAlgebra R X) (of R x)).coprod
      (LinearMap.toSpanSingleton R (FreeLieAlgebra R X) (of R x))).prod 0)

/-- The right-normed bracketing of noncommutative polynomials: the linear map to the free Lie
algebra that sends a word `x₁ ⋯ xₙ` to `⁅x₁, ⁅x₂, … ⁅xₙ₋₁, xₙ⁆⁆⁆` and the empty word to zero. -/
noncomputable def dynkin : FreeAlgebra R X →ₗ[R] FreeLieAlgebra R X :=
  LinearMap.fst R _ _ ∘ₗ LinearMap.applyₗ ((0, 1) : FreeLieAlgebra R X × R) ∘ₗ
    (dynkinAux R X).toLinearMap

variable {R X}

/-- The auxiliary action of a variable. -/
theorem dynkinAux_ι (x : X) (ℓ : FreeLieAlgebra R X) (c : R) :
    dynkinAux R X (FreeAlgebra.ι R x) (ℓ, c) = (⁅of R x, ℓ⁆ + c • of R x, 0) := by
  simp [dynkinAux]

/-- The right-normed bracketing is the first coordinate of the auxiliary action on `(0, 1)`. -/
theorem dynkin_apply (t : FreeAlgebra R X) : dynkin R X t = (dynkinAux R X t (0, 1)).1 := rfl

/-- The auxiliary action multiplies the scalar coordinate by the constant term. -/
theorem dynkinAux_snd (t : FreeAlgebra R X) (p : FreeLieAlgebra R X × R) :
    (dynkinAux R X t p).2 = FreeAlgebra.algebraMapInv t * p.2 := by
  induction t using FreeAlgebra.induction generalizing p with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x => obtain ⟨ℓ, c⟩ := p; rw [dynkinAux_ι]; simp [FreeAlgebra.algebraMapInv]
  | add a b ha hb => simp [ha, hb, add_mul]
  | mul a b ha hb => simp [ha, hb, mul_assoc]

/-- On pairs with scalar coordinate zero the auxiliary action is the action by brackets. -/
theorem dynkinAux_fst_zero (t : FreeAlgebra R X) (ℓ : FreeLieAlgebra R X) :
    dynkinAux R X t (ℓ, 0) = (adjointRep R X t ℓ, 0) := by
  induction t using FreeAlgebra.induction generalizing ℓ with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x => rw [dynkinAux_ι]; simp [adjointRep]
  | add a b ha hb => simp [ha, hb]
  | mul a b ha hb => simp [ha, hb]

/-- The right-normed bracketing of a product: `s` acts by brackets on the bracketing of `t`, and
the constant term of `t` contributes the bracketing of `s`. -/
theorem dynkin_mul (s t : FreeAlgebra R X) :
    dynkin R X (s * t) =
      adjointRep R X s (dynkin R X t) + FreeAlgebra.algebraMapInv t • dynkin R X s := by
  have h : dynkinAux R X t (0, 1) = (dynkin R X t, 0) + FreeAlgebra.algebraMapInv t • (0, 1) := by
    ext
    · simp [dynkin_apply]
    · simp [dynkinAux_snd]
  rw [dynkin_apply, map_mul, Module.End.mul_apply, h, map_add, map_smul, dynkinAux_fst_zero]
  simp [dynkin_apply]

/-- The noncommutative polynomial of a Lie element has no constant term. -/
theorem algebraMapInv_toFreeAlgebra (u : FreeLieAlgebra R X) :
    FreeAlgebra.algebraMapInv (toFreeAlgebra R X u) = 0 := by
  have h : (FreeAlgebra.algebraMapInv (R := R) (X := X)).toLieHom.comp (toFreeAlgebra R X) = 0 := by
    ext x
    simp [toFreeAlgebra, FreeAlgebra.algebraMapInv]
  exact LieHom.congr_fun h u

/-- The noncommutative polynomial of a Lie element `u` acts on the free Lie algebra by
`⁅u, ·⁆`. -/
theorem adjointRep_toFreeAlgebra (u : FreeLieAlgebra R X) :
    adjointRep R X (toFreeAlgebra R X u) = LieAlgebra.ad R (FreeLieAlgebra R X) u := by
  have h : (adjointRep R X).toLieHom.comp (toFreeAlgebra R X) =
      LieAlgebra.ad R (FreeLieAlgebra R X) := by
    ext x
    simp [toFreeAlgebra, adjointRep]
  exact LieHom.congr_fun h u

/-- The right-normed bracketing of the polynomial of a Lie element is a derivation of the free
Lie algebra. -/
theorem dynkin_toFreeAlgebra_lie (u v : FreeLieAlgebra R X) :
    dynkin R X (toFreeAlgebra R X ⁅u, v⁆) =
      ⁅u, dynkin R X (toFreeAlgebra R X v)⁆ + ⁅dynkin R X (toFreeAlgebra R X u), v⁆ := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, dynkin_mul, dynkin_mul,
    algebraMapInv_toFreeAlgebra, algebraMapInv_toFreeAlgebra, zero_smul, zero_smul, add_zero,
    add_zero, adjointRep_toFreeAlgebra, adjointRep_toFreeAlgebra, LieAlgebra.ad_apply,
    LieAlgebra.ad_apply, sub_eq_add_neg, lie_skew _ v]

/-- The right-normed bracketing of a variable is the generator. -/
theorem dynkin_toFreeAlgebra_of (x : X) : dynkin R X (toFreeAlgebra R X (of R x)) = of R x := by
  rw [toFreeAlgebra, lift_of_apply, dynkin_apply, dynkinAux_ι]
  simp

/-- The right-normed bracketing of the polynomial of a Lie monomial with `n` letters is `n`
times the monomial. -/
theorem dynkin_toFreeAlgebra_monomial (m : FreeMagma X) :
    dynkin R X (toFreeAlgebra R X (monomial R X m)) = m.length • monomial R X m := by
  induction m with
  | ih1 x =>
    rw [monomial_of, dynkin_toFreeAlgebra_of, show (FreeMagma.of x).length = 1 from rfl, one_smul]
  | ih2 a b ha hb =>
    rw [monomial_mul, dynkin_toFreeAlgebra_lie, ha, hb,
      show (a * b).length = a.length + b.length from rfl, lie_nsmul, nsmul_lie, add_nsmul,
      add_comm]

/-- The Dynkin–Specht–Wever identity: the right-normed bracketing of the noncommutative
polynomial of a homogeneous Lie element of degree `n` is `n` times that element. -/
theorem dynkin_toFreeAlgebra_of_mem {n : ℕ} {ℓ : FreeLieAlgebra R X}
    (hℓ : ℓ ∈ gradedPart R X n) : dynkin R X (toFreeAlgebra R X ℓ) = n • ℓ := by
  induction hℓ using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m, hm, rfl⟩ := ha
    rw [dynkin_toFreeAlgebra_monomial, show m.length = n from hm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, nsmul_add]
  | smul r x _ hx => rw [map_smul, map_smul, hx, smul_comm]

/-! ### Characteristic zero -/

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero, a homogeneous Lie element whose noncommutative
polynomial vanishes is zero. -/
theorem eq_zero_of_toFreeAlgebra_eq_zero {n : ℕ} {ℓ : FreeLieAlgebra K X}
    (hℓ : ℓ ∈ gradedPart K X n) (h : toFreeAlgebra K X ℓ = 0) : ℓ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rwa [gradedPart_zero, Submodule.mem_bot] at hℓ
  · have h1 := dynkin_toFreeAlgebra_of_mem hℓ
    rw [h, map_zero, ← Nat.cast_smul_eq_nsmul K] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Over a field of characteristic zero, homogeneous Lie elements of the same degree with the
same noncommutative polynomial are equal. -/
theorem eq_of_toFreeAlgebra_eq {n : ℕ} {ℓ ℓ' : FreeLieAlgebra K X} (hℓ : ℓ ∈ gradedPart K X n)
    (hℓ' : ℓ' ∈ gradedPart K X n) (h : toFreeAlgebra K X ℓ = toFreeAlgebra K X ℓ') : ℓ = ℓ' :=
  sub_eq_zero.mp (eq_zero_of_toFreeAlgebra_eq_zero (Submodule.sub_mem _ hℓ hℓ')
    (by rw [map_sub, h, sub_self]))

/-- Over a field of characteristic zero the homogeneous parts of the free Lie algebra are
independent. -/
theorem iSupIndep_gradedPart : iSupIndep (gradedPart K X) := by
  intro n
  rw [Submodule.disjoint_def]
  intro u hu hu'
  refine eq_zero_of_toFreeAlgebra_eq_zero hu ?_
  have h1 := toFreeAlgebra_mem_gradedPart hu
  have h2 : toFreeAlgebra K X u ∈ ⨆ e, ⨆ (_ : e ≠ n), FreeAlgebra.gradedPart K X e := by
    have hle : ⨆ e, ⨆ (_ : e ≠ n), gradedPart K X e ≤
        (⨆ e, ⨆ (_ : e ≠ n), FreeAlgebra.gradedPart K X e).comap
          (toFreeAlgebra K X : FreeLieAlgebra K X →ₗ[K] FreeAlgebra K X) :=
      iSup₂_le fun e he v hv =>
        Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem he (toFreeAlgebra_mem_gradedPart hv))
    exact hle hu'
  exact (Submodule.disjoint_def.mp (FreeAlgebra.iSupIndep_gradedPart n)) _ h1 h2

/-- Over a field of characteristic zero the free Lie algebra is the direct sum of its
homogeneous parts. -/
theorem isInternal_gradedPart : DirectSum.IsInternal (gradedPart K X) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_gradedPart iSup_gradedPart

/-- Over a field of characteristic zero the map from the free Lie algebra to the noncommutative
polynomials is injective. -/
theorem toFreeAlgebra_injective : Function.Injective (toFreeAlgebra K X) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hu' : u ∈ ⨆ n, gradedPart K X n := by rw [iSup_gradedPart]; exact Submodule.mem_top
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hu'
  have key : ∀ n, toFreeAlgebra K X (f n) = 0 := by
    intro n
    apply (FreeAlgebra.basisFreeMonoid K X).repr.injective
    ext w
    rw [map_zero, Finsupp.zero_apply]
    by_cases hw : w.length = n
    · have h1 := congrArg (fun t => (FreeAlgebra.basisFreeMonoid K X).repr t w) hu
      simp only [map_zero, Finsupp.zero_apply] at h1
      rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single n] at h1
      · exact h1
      · intro m _ hmn
        exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart (toFreeAlgebra_mem_gradedPart (hf m))
          (hw.trans_ne hmn.symm)
      · intro hn
        rw [Finsupp.notMem_support_iff.mp hn, map_zero, map_zero, Finsupp.zero_apply]
    · exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart (toFreeAlgebra_mem_gradedPart (hf n)) hw
  have h0 : ∀ n, f n = 0 := fun n => eq_zero_of_toFreeAlgebra_eq_zero (hf n) (key n)
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun n _ => h0 n

end CharZero

end FreeLieAlgebra
