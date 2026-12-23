import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Layers
import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Products
import Mathlib.Algebra.BigOperators.Field

/-!
# The `2m`-valent vertices map coordinates to coordinates

For two colours `s ≠ t` with `m_st` finite suppose that the function on the dihedral group of `s`
and `t` which is the product of the positive roots at `1` and zero elsewhere is a sum of functions
`w ↦ p w(q)`, for polynomials `p` and `q`. Then the localization matrix of the `2m_st`-valent vertex
maps coordinates of elements of Bott–Samelson bimodules to such coordinates.
-/

noncomputable section

open Module CoxeterMatrix CoxeterMatrix.Realization
open CoxeterSystem (braidWord)

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The sums of functions `w ↦ p w(q)` on the Coxeter group, for homogeneous polynomials `p` and `q`
whose degrees add up to `d`. -/
def twistedFunctions (d : ℤ) : Submodule k (W → SymmetricAlgebra k (Dual k h)) :=
  Submodule.span k {F | ∃ (i j : ℤ) (p q : SymmetricAlgebra k (Dual k h)),
    p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i ∧
      q ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) j ∧ i + j = d ∧
        F = fun w => p * P.polyAction cs w q}

variable {P cs} [IsDomain k]

omit [IsDomain k] in
/-- A computation with an endomorphism of a field that changes the sign of `α`. -/
theorem div_add_map_div {K : Type*} [Field K] (σ : K →+* K) {α q r q' : K} (hα : α ≠ 0)
    (hσ : σ α = -α) (h : α * q' = q - σ q) : q / α + σ ((q - α * r) / α) = q' - σ r := by
  rw [sub_div, mul_div_cancel_left₀ _ hα, map_sub, map_div₀, hσ,
    ← mul_div_cancel_left₀ q' hα, h, div_neg, sub_div]
  ring

/-- The part of the sum below on which the first colour `s` is not used. -/
theorem sum_div_false {s : B} {x : List B}
    {b f : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hb : ∀ e : List Bool, e.length = x.length → b (false :: e) = f e)
    (p : FractionRing (SymmetricAlgebra k (Dual k h))) :
    ∑ g ∈ bitLists x.length, b (false :: g) / P.subexpressionProduct cs (s :: x) (false :: g) *
        P.fractionAction cs (subexpression cs (s :: x) (false :: g)) p =
      (∑ g ∈ bitLists x.length, f g / P.subexpressionProduct cs x g *
        P.fractionAction cs (subexpression cs x g) p) / P.fractionRoot s := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hb g (mem_bitLists.1 hg)]
  simp only [subexpressionProduct, subexpression, cond_false, fractionAction_one, one_mul,
    RingHom.id_apply]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div, mul_comm (P.fractionRoot s)]

/-- The part of the sum below on which the first colour `s` is used. -/
theorem sum_div_true {s : B} {x : List B}
    {b f : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hb : ∀ e : List Bool, e.length = x.length →
      b (true :: e) = P.fractionAction cs (cs.simple s) (f e))
    (p : FractionRing (SymmetricAlgebra k (Dual k h))) :
    ∑ g ∈ bitLists x.length, b (true :: g) / P.subexpressionProduct cs (s :: x) (true :: g) *
        P.fractionAction cs (subexpression cs (s :: x) (true :: g)) p =
      P.fractionAction cs (cs.simple s) ((∑ g ∈ bitLists x.length,
        f g / P.subexpressionProduct cs x g *
          P.fractionAction cs (subexpression cs x g) p) / P.fractionRoot s) := by
  rw [Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hb g (mem_bitLists.1 hg)]
  simp only [subexpressionProduct, subexpression, cond_true, fractionAction_mul,
    RingHom.comp_apply]
  rw [← map_div₀, ← map_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
    mul_comm (P.fractionRoot s)]

/-- The sum of the coordinates of an element of a Bott–Samelson bimodule, divided by the products of
the roots along the subexpressions, is a polynomial; so is the sum with a polynomial moved by the
subexpressions. -/
theorem IsCoordinate.exists_sum_eq (hα : ∀ s, P.fractionRoot s ≠ 0) {x : List B} {n : ℤ}
    {b : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hb : IsCoordinate P cs x n b) {i : ℤ} {p : SymmetricAlgebra k (Dual k h)}
    (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    ∃ q ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) (i + n - 2 * x.length),
      ∑ g ∈ bitLists x.length, b g / P.subexpressionProduct cs x g *
        P.fractionAction cs (subexpression cs x g) (algebraMap _ _ p) = algebraMap _ _ q := by
  induction x generalizing n b with
  | nil =>
    obtain ⟨q, hq, hb⟩ := hb
    refine ⟨p * q, ?_, ?_⟩
    · simpa using SetLike.mul_mem_graded hp hq
    · simp [bitLists, subexpressionProduct, subexpression, fractionAction_one, hb, mul_comm]
  | cons s x ih =>
    obtain ⟨f, u, hf, hu, hb⟩ := hb
    obtain ⟨q, hq, hq'⟩ := ih hf
    obtain ⟨r, hr, hr'⟩ := ih hu
    obtain ⟨q₁, hq₁, hq₁'⟩ := exists_root_mul_eq P cs s hq
    refine ⟨q₁ - P.polyAction cs (cs.simple s) r, sub_mem ?_ ?_, ?_⟩
    · convert hq₁ using 2
      push_cast [List.length_cons]
      ring
    · convert polyAction_mem P cs (cs.simple s) hr using 2
      push_cast [List.length_cons]
      ring
    · have h1 : P.fractionRoot s * algebraMap _ _ q₁ = algebraMap _ _ q -
          P.fractionAction cs (cs.simple s) (algebraMap _ _ q) := by
        rw [fractionAction_algebraMap, ← map_sub, ← hq₁', map_mul]
        rfl
      have h2 : ∑ g ∈ bitLists x.length, (f g - P.fractionRoot s * u g) /
          P.subexpressionProduct cs x g *
            P.fractionAction cs (subexpression cs x g) (algebraMap _ _ p) =
          algebraMap _ _ q - P.fractionRoot s * algebraMap _ _ r := by
        rw [← hq', ← hr', Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring
      have h3 := sum_div_false (P := P) (cs := cs) (s := s) (b := b) (f := f)
        (fun e he => (hb e he).1) (algebraMap _ _ p)
      have h4 := sum_div_true (P := P) (cs := cs) (s := s) (b := b)
        (f := fun e => f e - P.fractionRoot s * u e) (fun e he => (hb e he).2) (algebraMap _ _ p)
      rw [hq'] at h3
      rw [h2] at h4
      rw [List.length_cons, sum_bitLists_succ, h3, h4, map_sub, ← fractionAction_algebraMap]
      exact div_add_map_div (P.fractionAction cs (cs.simple s)) (hα s)
        (fractionAction_simple_root s) h1

/-- The sum with a function `w ↦ p w(q)` of the Coxeter group in place of a polynomial gives
coordinates for another sequence. -/
theorem IsCoordinate.sum_twisted (hα : ∀ s, P.fractionRoot s ≠ 0) {x r : List B} (y : List B)
    {n n' d : ℤ} {b c : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hb : IsCoordinate P cs x n b) (hc : IsCoordinate P cs r n' c)
    {F : W → SymmetricAlgebra k (Dual k h)} (hF : F ∈ twistedFunctions P cs d) :
    IsCoordinate P cs (y ++ r) (d + n - 2 * x.length + n') fun f =>
      (∑ g ∈ bitLists x.length, b g / P.subexpressionProduct cs x g *
        P.fractionAction cs (subexpression cs x g) (algebraMap _ _
          (F ((subexpression cs x g)⁻¹ * subexpression cs y (f.take y.length))))) *
        P.fractionAction cs (subexpression cs y (f.take y.length)) (c (f.drop y.length)) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, j, p, q, hp, hq, rfl, rfl⟩ := hF
    obtain ⟨q', hq', hsum⟩ := hb.exists_sum_eq hα hp
    have h1 := (hc.polynomial_mul hq).twisted y hq'
    rw [show i + n - 2 * x.length + (j + n') = i + j + n - 2 * x.length + n' by ring] at h1
    refine h1.congr fun f _ => ?_
    rw [← hsum, map_mul, ← mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have h2 : P.fractionAction cs (subexpression cs x g) (algebraMap _ _ (P.polyAction cs
        ((subexpression cs x g)⁻¹ * subexpression cs y (f.take y.length)) q)) =
          P.fractionAction cs (subexpression cs y (f.take y.length)) (algebraMap _ _ q) := by
      rw [← fractionAction_algebraMap, ← RingHom.comp_apply, ← fractionAction_mul,
        mul_inv_cancel_left]
    rw [map_mul, map_mul, h2, mul_assoc]
  | zero =>
    refine (isCoordinate_zero _ _).congr fun f _ => ?_
    simp
  | add F G _ _ hF hG =>
    refine (hF.add hG).congr fun f _ => ?_
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, add_mul]
  | smul t F _ hF =>
    have h1 := hF.polynomial_mul (SetLike.algebraMap_mem_graded
      (SymmetricAlgebra.doubledIntGrading k (Dual k h)) t)
    rw [zero_add] at h1
    refine h1.congr fun f _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have h2 : P.fractionAction cs (subexpression cs x g) (algebraMap _ _
        (algebraMap k (SymmetricAlgebra k (Dual k h)) t)) =
          algebraMap _ _ (algebraMap k (SymmetricAlgebra k (Dual k h)) t) := by
      rw [fractionAction_algebraMap, AlgHom.commutes]
    rw [Pi.smul_apply, Algebra.smul_def, map_mul, map_mul, h2]
    ring

/-- The products of simple reflections along the subexpressions of a sequence of two colours lie in
their dihedral group. -/
theorem subexpression_mem_closure {s t : B} {x : List B} (hx : ∀ a ∈ x, a = s ∨ a = t)
    (e : List Bool) :
    subexpression cs x e ∈ Subgroup.closure {cs.simple s, cs.simple t} := by
  induction x generalizing e with
  | nil => exact one_mem _
  | cons a x ih =>
    cases e with
    | nil => exact one_mem _
    | cons b e =>
      refine mul_mem ?_ (ih (fun a ha => hx a (List.mem_cons_of_mem _ ha)) e)
      cases b
      · exact one_mem _
      · refine Subgroup.subset_closure ?_
        rcases hx a List.mem_cons_self with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl

variable (P cs) in
/-- The function on the dihedral group of the colours `s` and `t` which is the product of the
positive roots at `1` and zero elsewhere is a sum of functions `w ↦ p w(q)`. -/
def HasPointFunction (s t : B) : Prop :=
  ∃ F ∈ twistedFunctions P cs (2 * M s t),
    algebraMap _ _ (F 1) = P.rootProduct cs (braidWord M s t) ∧
      ∀ w ∈ Subgroup.closure {cs.simple s, cs.simple t}, w ≠ 1 → F w = 0

/-- The letters of an alternating word. -/
theorem mem_alternatingWord {s t a : B} {n : ℕ} (ha : a ∈ CoxeterSystem.alternatingWord s t n) :
    a = s ∨ a = t := by
  induction n with
  | zero => exact absurd ha List.not_mem_nil
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.mem_cons] at ha
    rcases ha with rfl | ha
    · split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact ih ha

/-- The `2m`-valent vertices map coordinates to coordinates. -/
theorem preservesCoordinates_vertex (hα : ∀ s, P.fractionRoot s ≠ 0) {s t : B} (hst : s ≠ t)
    (hm : M s t ≠ 0) (hF : HasPointFunction P cs s t) :
    PreservesCoordinates cs (.vertex s t hst hm : P.Generator) := by
  obtain ⟨F, hF, hF₁, hF₀⟩ := hF
  intro r n v hv
  have hx : (braidWord M s t).length = M s t := CoxeterSystem.length_alternatingWord s t _
  have hy : (braidWord M t s).length = M s t :=
    (CoxeterSystem.length_alternatingWord t s _).trans (M.symmetric t s)
  have hn : n + (Generator.vertex s t hst hm : P.Generator).degree +
      ((Generator.vertex s t hst hm : P.Generator).top.length : ℤ) -
        ((Generator.vertex s t hst hm : P.Generator).bottom.length : ℤ) = n := by
    change n + 0 + ((braidWord M t s).length : ℤ) - ((braidWord M s t).length : ℤ) = n
    rw [hx, hy]
    ring
  rw [hn]
  change IsCoordinate P cs (braidWord M t s ++ r) n fun f =>
    ∑ e ∈ bitLists (braidWord M s t).length, v (e ++ f.drop (braidWord M t s).length) *
      (Generator.vertex s t hst hm : P.Generator).entry cs e (f.take (braidWord M t s).length)
  refine IsCoordinate.append_induction (x := braidWord M s t) (r := r) (n := n)
    (motive := fun v => IsCoordinate P cs (braidWord M t s ++ r) n fun f =>
      ∑ e ∈ bitLists (braidWord M s t).length, v (e ++ f.drop (braidWord M t s).length) *
        (Generator.vertex s t hst hm : P.Generator).entry cs e
          (f.take (braidWord M t s).length)) ?_ ?_ ?_ hv
  · intro v w hvw hv
    refine hv.congr fun f hf => Finset.sum_congr rfl fun e he => ?_
    rw [hvw]
    rw [mem_bitLists] at he
    simp only [List.length_append, List.length_drop] at hf ⊢
    omega
  · intro v w hv hw
    refine (hv.add hw).congr fun f _ => ?_
    simp only [add_mul, Finset.sum_add_distrib]
  · intro i b c hb hc
    have h1 := hb.sum_twisted hα (braidWord M t s) hc hF
    rw [hx, show 2 * (M s t : ℤ) + i - 2 * M s t + (n - i) = n by ring] at h1
    refine h1.congr fun f hf => ?_
    rw [hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' : e.length = (braidWord M s t).length := (mem_bitLists.1 he).trans hx.symm
    have hf' : (f.take (braidWord M t s).length).length = (braidWord M t s).length := by
      rw [List.length_append] at hf
      rw [List.length_take]
      omega
    simp only [List.take_left' (mem_bitLists.1 he), List.drop_left' (mem_bitLists.1 he),
      Generator.entry]
    by_cases h2 : subexpression cs (braidWord M s t) e =
        subexpression cs (braidWord M t s) (f.take (braidWord M t s).length)
    · rw [if_pos ⟨he', hf', h2⟩, ← h2, inv_mul_cancel, hF₁]
      ring
    · rw [if_neg fun h3 => h2 h3.2.2, hF₀ _ (mul_mem (inv_mem (subexpression_mem_closure
        (fun a ha => mem_alternatingWord ha) e)) (subexpression_mem_closure
          (fun a ha => (mem_alternatingWord ha).symm) _)) fun h3 => h2 (inv_mul_eq_one.1 h3)]
      simp

end ComplementaryLemmas.DiagrammaticUnit
