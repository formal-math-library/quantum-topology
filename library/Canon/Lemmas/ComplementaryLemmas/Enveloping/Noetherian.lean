import Canon.Lemmas.ComplementaryLemmas.Enveloping.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Enveloping algebras are noetherian

Let `L` be a Lie algebra that is finite as a module over a noetherian commutative ring.  Then every
left ideal of the enveloping algebra of `L` is finitely generated: the leading forms of its elements
are an ideal in a polynomial ring, and a chain of left ideals becomes constant together with the
chain of these ideals.
-/

namespace ComplementaryLemmas.EnvelopingNoetherian

open Module Submodule UniversalEnvelopingAlgebra MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L σ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (g : σ → L)

/-- The polynomials in the elements `g i` of a Lie algebra, evaluated in the enveloping algebra with
the factors of each monomial in some order. -/
noncomputable def orderedEval : MvPolynomial σ R →ₗ[R] UniversalEnvelopingAlgebra R L :=
  (basisMonomials σ R).constr R fun s => (((Finsupp.toMultiset s).toList.map g).map (ι R)).prod

/-- The ordered evaluation of a monomial. -/
theorem orderedEval_monomial (s : σ →₀ ℕ) (c : R) : orderedEval g (monomial s c) =
    c • (((Finsupp.toMultiset s).toList.map g).map (ι R)).prod := by
  have : monomial s c = c • (basisMonomials σ R s) := by simp [smul_monomial]
  rw [this, map_smul, orderedEval, Basis.constr_basis]

/-- The ordered evaluation is multiplicative up to products with fewer factors. -/
theorem ι_mul_orderedEval_sub_mem (i : σ) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    ι R (g i) * orderedEval g p - orderedEval g (X i * p) ∈ shortProducts R L (d + 1) := by
  rw [p.as_sum, map_sum, Finset.mul_sum, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun s hs => ?_
  have hd : (Finsupp.toMultiset s).card = d := by
    rw [Finsupp.card_toMultiset, Finsupp.sum, hp.degree_eq_sum_deg_support hs]
    rfl
  have hl : (i :: (Finsupp.toMultiset s).toList).Perm
      (Finsupp.toMultiset (Finsupp.single i 1 + s)).toList := by
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Multiset.coe_toList, Multiset.coe_toList,
      map_add, Finsupp.toMultiset_single, one_smul, Multiset.singleton_add]
  have h := prod_sub_prod_mem (R := R) (hl.map g)
  rw [List.length_map, List.length_cons, Multiset.length_toList, hd] at h
  rw [orderedEval_monomial, ← pow_one (X i), ← monomial_single_add, orderedEval_monomial,
    mul_smul_comm, ← smul_sub]
  exact smul_mem _ _ (by simpa using h)

variable {g}

/-- Every product of elements of the Lie algebra has a leading form. -/
theorem exists_prod_sub_orderedEval_mem (hg : span R (Set.range g) = ⊤) (l : List L) :
    ∃ p : MvPolynomial σ R, p.IsHomogeneous l.length ∧
      (l.map (ι R)).prod - orderedEval g p ∈ shortProducts R L l.length := by
  induction l with
  | nil => exact ⟨monomial 0 1, isHomogeneous_monomial 1 rfl, by
      rw [orderedEval_monomial]
      simp⟩
  | cons x l ih =>
    obtain ⟨p, hp, h⟩ := ih
    have hx : x ∈ span R (Set.range g) := hg ▸ mem_top
    rw [List.map_cons, List.prod_cons, List.length_cons]
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨X i * p, add_comm 1 l.length ▸ (isHomogeneous_X R i).mul hp, ?_⟩
      have := add_mem (ι_mul_mem_shortProducts (g i) h) (ι_mul_orderedEval_sub_mem g i hp)
      rwa [mul_sub, sub_add_sub_cancel] at this
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨q, hq, h₁⟩ := hx
      obtain ⟨q', hq', h₂⟩ := hy
      refine ⟨q + q', hq.add hq', ?_⟩
      rw [map_add, map_add, add_mul, add_sub_add_comm]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨q, hq, h₁⟩ := hx
      refine ⟨c • q, (homogeneousSubmodule σ R _).smul_mem c hq, ?_⟩
      rw [map_smul, map_smul, smul_mul_assoc, ← smul_sub]
      exact smul_mem _ c h₁

/-- Every combination of products of at most `d` elements has a leading form of degree `d`. -/
theorem exists_sub_orderedEval_mem (hg : span R (Set.range g) = ⊤) {d : ℕ}
    {u : UniversalEnvelopingAlgebra R L} (hu : u ∈ shortProducts R L (d + 1)) :
    ∃ p : MvPolynomial σ R, p.IsHomogeneous d ∧ u - orderedEval g p ∈ shortProducts R L d := by
  induction hu using span_induction with
  | mem u hu =>
    obtain ⟨l, hl, rfl⟩ := hu
    rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with h | rfl
    · exact ⟨0, isHomogeneous_zero _ _ _, by simpa using prod_mem_shortProducts h⟩
    · exact exists_prod_sub_orderedEval_mem hg l
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q, hq, h₁⟩ := hx
    obtain ⟨q', hq', h₂⟩ := hy
    refine ⟨q + q', hq.add hq', ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem h₁ h₂
  | smul c x _ hx =>
    obtain ⟨q, hq, h₁⟩ := hx
    refine ⟨c • q, (homogeneousSubmodule σ R _).smul_mem c hq, ?_⟩
    rw [map_smul, ← smul_sub]
    exact smul_mem _ c h₁

variable (R L) in
/-- The products of fewer than `d` elements increase with `d`. -/
theorem monotone_shortProducts : Monotone (shortProducts R L) := fun _ _ h =>
  span_mono fun _ ⟨l, hl, e⟩ => ⟨l, hl.trans_le h, e⟩

/-- The products of few elements fill up the enveloping algebra. -/
theorem exists_mem_shortProducts (u : UniversalEnvelopingAlgebra R L) :
    ∃ d, u ∈ shortProducts R L d := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom R L t = u := Quotient.mk_surjective u
  suffices h : ∀ v, (∃ d, v ∈ shortProducts R L d) →
      ∃ d, mkAlgHom R L t * v ∈ shortProducts R L d by
    simpa using h 1 ⟨1, prod_mem_shortProducts (l := []) Nat.one_pos⟩
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rintro v ⟨d, hd⟩
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact ⟨d, smul_mem _ r hd⟩
  | ι x => exact fun v ⟨d, hd⟩ => ⟨d + 1, ι_mul_mem_shortProducts x hd⟩
  | mul a b ha hb =>
    intro v hv
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hv)
  | add a b ha hb =>
    intro v hv
    obtain ⟨⟨d, hd⟩, e, he⟩ := And.intro (ha v hv) (hb v hv)
    rw [map_add, add_mul]
    exact ⟨max d e, add_mem (monotone_shortProducts R L (le_max_left d e) hd)
      (monotone_shortProducts R L (le_max_right d e) he)⟩

/-- The homogeneous parts of a multiple of a variable. -/
theorem homogeneousComponent_succ_X_mul (i : σ) (p : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent (d + 1) (X i * p) = X i * homogeneousComponent d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    have h : (monomial s c).IsHomogeneous s.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem ((isHomogeneous_X R i).mul h), homogeneousComponent_of_mem h,
      mul_ite, mul_zero]
    exact if_congr (by omega) rfl rfl
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]

variable (g) in
/-- The homogeneous parts of the polynomial `p` are leading forms of elements of the left ideal
`I`. -/
def IsLeadingForm (I : Ideal (UniversalEnvelopingAlgebra R L)) (p : MvPolynomial σ R) : Prop :=
  ∀ d, ∃ a ∈ I, a - orderedEval g (homogeneousComponent d p) ∈ shortProducts R L d

/-- Sums of leading forms are leading forms. -/
theorem IsLeadingForm.add {I : Ideal (UniversalEnvelopingAlgebra R L)} {p q : MvPolynomial σ R}
    (hp : IsLeadingForm g I p) (hq : IsLeadingForm g I q) : IsLeadingForm g I (p + q) := fun d => by
  obtain ⟨a, ha, h₁⟩ := hp d
  obtain ⟨b, hb, h₂⟩ := hq d
  refine ⟨a + b, add_mem ha hb, ?_⟩
  rw [map_add, map_add, add_sub_add_comm]
  exact add_mem h₁ h₂

/-- Multiples of leading forms by a variable are leading forms. -/
theorem IsLeadingForm.X_mul {I : Ideal (UniversalEnvelopingAlgebra R L)} {p : MvPolynomial σ R}
    (hp : IsLeadingForm g I p) (i : σ) : IsLeadingForm g I (X i * p)
  | 0 => ⟨0, zero_mem _, by
    rw [homogeneousComponent_zero, ← constantCoeff_eq, map_mul, constantCoeff_X, zero_mul, map_zero,
      map_zero, sub_zero]
    exact zero_mem _⟩
  | d + 1 => by
    obtain ⟨a, ha, h⟩ := hp d
    refine ⟨ι R (g i) * a, I.mul_mem_left _ ha, ?_⟩
    have := add_mem (ι_mul_mem_shortProducts (g i) h)
      (ι_mul_orderedEval_sub_mem g i (homogeneousComponent_isHomogeneous d p))
    rwa [mul_sub, sub_add_sub_cancel, ← homogeneousComponent_succ_X_mul] at this

variable (g) in
/-- The leading forms of the elements of a left ideal form an ideal of the polynomial ring. -/
def leadingForms (I : Ideal (UniversalEnvelopingAlgebra R L)) : Ideal (MvPolynomial σ R) where
  carrier := {p | IsLeadingForm g I p}
  add_mem' := .add
  zero_mem' d := ⟨0, zero_mem _, by simp⟩
  smul_mem' q p hp := by
    rw [smul_eq_mul]
    induction q using MvPolynomial.induction_on generalizing p with
    | C c =>
      intro d
      obtain ⟨a, ha, h⟩ := hp d
      refine ⟨c • a, I.smul_of_tower_mem c ha, ?_⟩
      rw [homogeneousComponent_C_mul, C_mul', map_smul, ← smul_sub]
      exact smul_mem _ c h
    | add q q' hq hq' =>
      rw [add_mul]
      exact (hq p hp).add (hq' p hp)
    | mul_X q i hq =>
      rw [mul_assoc]
      exact hq _ (hp.X_mul i)

/-- Left ideals that lie in each other and have the same leading forms agree. -/
theorem strictMono_leadingForms (hg : span R (Set.range g) = ⊤) :
    StrictMono (leadingForms (R := R) g) := by
  intro I J hIJ
  refine lt_of_le_not_ge (fun p hp d => (hp d).imp fun a ha => ⟨hIJ.le ha.1, ha.2⟩) fun h =>
    hIJ.not_ge fun u hu => ?_
  obtain ⟨d, hd⟩ := exists_mem_shortProducts u
  induction d generalizing u with
  | zero =>
    have : u = 0 := by simpa [shortProducts] using hd
    exact this ▸ zero_mem I
  | succ d ih =>
    obtain ⟨p, hp, hup⟩ := exists_sub_orderedEval_mem hg hd
    have hpJ : p ∈ leadingForms g J := fun e => by
      rw [homogeneousComponent_of_mem hp]
      split_ifs with he
      · exact ⟨u, hu, he ▸ hup⟩
      · exact ⟨0, zero_mem _, by simp⟩
    obtain ⟨a, ha, hap⟩ := h hpJ d
    rw [homogeneousComponent_eq_self hp] at hap
    have := ih (u - a) (sub_mem hu (hIJ.le ha)) (by simpa using sub_mem hup hap)
    simpa using add_mem this ha

/-- **The enveloping algebra of a Lie algebra that is finite over a noetherian ring is
noetherian.** -/
theorem isNoetherianRing [IsNoetherianRing R] [Module.Finite R L] :
    IsNoetherianRing (UniversalEnvelopingAlgebra R L) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := L)
  rw [isNoetherianRing_iff, isNoetherian_iff']
  have : WellFoundedGT (Ideal (MvPolynomial (Fin n) R)) :=
    isNoetherian_iff'.1 (isNoetherianRing_iff.1 inferInstance)
  exact (strictMono_leadingForms hg).wellFoundedGT

end ComplementaryLemmas.EnvelopingNoetherian
