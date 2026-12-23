import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial

universe u

open CategoryTheory Limits Order TopologicalSpace Polynomial

noncomputable section

namespace AlgebraicGeometry.ChowRingWidening

section Concentrated
variable {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] (φ : ∀ n, A n →+ ℤ) (ψ : ∀ n, ℤ →+ A n)
  (hψφ : ∀ n a, ψ n (φ n a) = a) (hφψ : ∀ m, φ 0 (ψ 0 m) = m)
  (hsub : ∀ n, n ≠ 0 → Subsingleton (A n))

/-- Transport of `ψ n z` along `n = m` in the graded monoid.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem sigma_mk_ψ {n m : ℕ} (h : n = m) (z : ℤ) :
    (⟨n, ψ n z⟩ : GradedMonoid A) = ⟨m, ψ m z⟩ := by subst h; rfl

omit [∀ n, AddCommGroup (A n)] in
include hsub in
/-- Where every `A n` with `n ≠ 0` is a subsingleton (`hsub`), any two elements of the same nonzero
degree agree in the graded monoid.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem sigma_eq_of_ne_zero {n m : ℕ} (h : n = m) (hn : n ≠ 0) (x : A n) (y : A m) :
    (⟨n, x⟩ : GradedMonoid A) = ⟨m, y⟩ := by
  subst h; have := hsub n hn; rw [Subsingleton.elim x y]

/-- The graded commutative ring `ℤ` concentrated in degree `0`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
@[instance_reducible]
def concentratedGCommRing : DirectSum.GCommRing A :=
  have hφψ' : ∀ n, n = 0 → ∀ m, φ n (ψ n m) = m := by rintro n rfl; exact hφψ
  { one := ψ 0 1
    mul := fun {i j} a b ↦ ψ (i + j) (φ i a * φ j b)
    one_mul := by
      rintro ⟨i, a⟩
      show (⟨0 + i, ψ (0 + i) (φ 0 (ψ 0 1) * φ i a)⟩ : GradedMonoid A) = ⟨i, a⟩
      rw [hφψ, one_mul, sigma_mk_ψ ψ (zero_add i), hψφ]
    mul_one := by
      rintro ⟨i, a⟩
      show (⟨i + 0, ψ (i + 0) (φ i a * φ 0 (ψ 0 1))⟩ : GradedMonoid A) = ⟨i, a⟩
      rw [hφψ, mul_one, sigma_mk_ψ ψ (add_zero i), hψφ]
    mul_assoc := by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
      show (⟨i + j + k, ψ (i + j + k) (φ (i + j) (ψ (i + j) (φ i a * φ j b)) * φ k c)⟩ :
        GradedMonoid A) = ⟨i + (j + k), ψ _ (φ i a * φ (j + k) (ψ (j + k) (φ j b * φ k c)))⟩
      by_cases h : i + j + k = 0
      · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
        rw [hφψ' (0 + 0) rfl, hφψ' (0 + 0) rfl, mul_assoc]
      · exact sigma_eq_of_ne_zero hsub (add_assoc i j k) h _ _
    gnpow := fun n {i} a ↦ ψ (n • i) (φ i a ^ n)
    gnpow_zero' := by
      rintro ⟨i, a⟩
      show (⟨0 • i, ψ (0 • i) (φ i a ^ 0)⟩ : GradedMonoid A) = ⟨0, ψ 0 1⟩
      rw [pow_zero, sigma_mk_ψ ψ (zero_smul ℕ i)]
    gnpow_succ' := by
      rintro n ⟨i, a⟩
      show (⟨(n + 1) • i, ψ _ (φ i a ^ (n + 1))⟩ : GradedMonoid A) =
        ⟨n • i + i, ψ _ (φ (n • i) (ψ (n • i) (φ i a ^ n)) * φ i a)⟩
      by_cases h : i = 0
      · subst h
        rw [hφψ' (n • 0) (smul_zero n), pow_succ, sigma_mk_ψ ψ (succ_nsmul 0 n)]
      · exact sigma_eq_of_ne_zero hsub (succ_nsmul i n) (by simp [h]) _ _
    mul_comm := by
      rintro ⟨i, a⟩ ⟨j, b⟩
      show (⟨i + j, ψ (i + j) (φ i a * φ j b)⟩ : GradedMonoid A) = ⟨j + i, ψ _ (φ j b * φ i a)⟩
      rw [mul_comm, sigma_mk_ψ ψ (add_comm i j)]
    mul_zero := fun a ↦ by simp
    zero_mul := fun b ↦ by simp
    mul_add := fun a b c ↦ by simp [mul_add]
    add_mul := fun a b c ↦ by simp [add_mul]
    natCast := fun n ↦ ψ 0 n
    natCast_zero := by simp
    natCast_succ := fun n ↦ by simp
    intCast := fun n ↦ ψ 0 n
    intCast_ofNat := fun n ↦ rfl
    intCast_negSucc_ofNat := fun n ↦ by rw [Int.negSucc_eq, ← map_neg]; push_cast; rfl }

end Concentrated

/-- There are no nonzero cycles rationally equivalent to zero in codimension `0`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem rationalEquivalence_zero_eq_bot (X : Scheme.{u}) : X.rationalEquivalence 0 = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 fun c hc ↦ ?_
  obtain ⟨W, ι, _, _, _, g, _, h, _⟩ := hc
  simp at h

section Line
variable (K : Type u) [Field K]
local notation "L" => Spec (CommRingCat.of K[X])

/-- `dim K[X] = 1`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem ringKrullDim_polynomial_field : ringKrullDim K[X] = 1 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; rfl

/-- On `𝔸¹` coheight is the height of the prime.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_coheight_eq_height (x : L) : coheight x = x.asIdeal.height :=
  (idealHeight_eq_coheight _ x).symm

/-- The closed points of `𝔸¹` have coheight one.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_coheight_of_ne_bot {x : L} (hx : x.asIdeal ≠ ⊥) : coheight x = 1 := by
  rw [line_coheight_eq_height]
  have h1 : (x.asIdeal.height : WithBot ℕ∞) ≤ 1 := by
    have := x.isPrime
    rw [← ringKrullDim_polynomial_field K]; exact Ideal.height_le_ringKrullDim_of_isPrime
  have h0 : x.asIdeal.height ≠ 0 := fun h ↦ hx (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have h1' : x.asIdeal.height ≤ 1 := by exact_mod_cast h1
  exact le_antisymm h1' (Order.one_le_iff_ne_zero.2 h0)

/-- The generic point of `𝔸¹` has coheight zero.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_coheight_of_eq_bot {x : L} (hx : x.asIdeal = ⊥) : coheight x = 0 := by
  rw [line_coheight_eq_height, hx, Ideal.height_bot]

/-- Every point of `𝔸¹` has coheight at most one.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_coheight_le_one (x : L) : coheight x ≤ 1 := by
  by_cases hx : x.asIdeal = ⊥
  · rw [line_coheight_of_eq_bot K hx]; exact zero_le_one
  · rw [line_coheight_of_ne_bot K hx]

/-- The generic point of `𝔸¹` is the zero ideal.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_genericPoint_asIdeal : (genericPoint L).asIdeal = ⊥ := by
  rw [genericPoint_eq_bot_of_affine]; rfl

/-- The zero ideal is the generic point of `𝔸¹`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_eq_genericPoint {x : L} (hx : x.asIdeal = ⊥) : x = genericPoint L :=
  PrimeSpectrum.ext (hx.trans (line_genericPoint_asIdeal K).symm)

/-- `Z^n(𝔸¹) = 0` for `n ≥ 2`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_cycles_eq_bot {n : ℕ} (hn : 2 ≤ n) : (L).cycles n = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun c hc ↦
    Function.locallyFinsuppWithin.ext fun x ↦ by_contra fun hx ↦ ?_
  have h := (show ∀ x, c x ≠ 0 → coheight x = n from hc) x hx
  have := h ▸ line_coheight_le_one K x
  have : n ≤ 1 := by exact_mod_cast this
  omega

/-- The whole of a nonempty scheme is a nonempty open.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
instance nonempty_top_opens (X : Scheme.{u}) [Nonempty X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨Classical.arbitrary X, trivial⟩⟩

/-- The polynomial generating the prime of a point of `𝔸¹`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def linePoly (x : L) : K[X] := Submodule.IsPrincipal.generator x.asIdeal

/-- The prime of a point of `𝔸¹` is generated by `linePoly`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_asIdeal_eq (x : L) : x.asIdeal = Ideal.span {linePoly K x} :=
  (Ideal.span_singleton_generator x.asIdeal).symm

/-- The function `p_x` on `𝔸¹` as a global section.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def lineSection (x : L) : Γ(L, ⊤) := (Scheme.ΓSpecIso (.of K[X])).inv (linePoly K x)

/-- The non-vanishing locus of `p_x`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_mem_basicOpen_iff (x w : L) :
    w ∈ (L).basicOpen (lineSection K x) ↔ linePoly K x ∉ w.asIdeal := by
  rw [lineSection, basicOpen_eq_of_affine]; rfl

/-- The germ of `p_x` at `w`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_germ_eq (x w : L) :
    (L).presheaf.germ ⊤ w trivial (lineSection K x) =
      @algebraMap (CommRingCat.of K[X]) _ _ _ (StructureSheaf.stalkAlgebra _ w) (linePoly K x) :=
  rfl

/-- `p_x ≠ 0` at a closed point.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem linePoly_ne_zero {x : L} (hx : x.asIdeal ≠ ⊥) : linePoly K x ≠ 0 := fun h ↦
  hx (by rw [line_asIdeal_eq, h, Ideal.span_singleton_eq_bot])

/-- For a closed point `x`, `p_x` is a nonzero rational function.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem lineFun_ne_zero {x : L} (hx : x.asIdeal ≠ ⊥) :
    (L).germToFunctionField ⊤ (lineSection K x) ≠ 0 := by
  rw [Ne, ← map_zero ((L).germToFunctionField ⊤).hom,
    (Scheme.germToFunctionField_injective (L) ⊤).eq_iff, lineSection, ← map_zero
    (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv.hom,
    ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1).eq_iff]
  exact linePoly_ne_zero K hx

/-- For a closed point `x`, `p_x` vanishes to order one at `x`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_ord_self {x : L} (hx : x.asIdeal ≠ ⊥) :
    Scheme.ord ((L).germToFunctionField ⊤ (lineSection K x)) x = 1 := by
  have hc := line_coheight_of_ne_bot K hx
  have hf := lineFun_ne_zero K hx
  rw [Scheme.ord_eq_iff hc hf, Scheme.ordHom, ← Scheme.algebraMap_germ_eq_germToFunctionField _
    (show x ∈ (⊤ : (L).Opens) from trivial)]
  have := x.isPrime
  let _ : Algebra (CommRingCat.of K[X]) ((L).presheaf.stalk x) := StructureSheaf.stalkAlgebra _ x
  have : IsLocalization.AtPrime ((L).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ x
  have : IsDiscreteValuationRing ((L).presheaf.stalk x) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain K[X] hx _
  have hirr : Irreducible ((L).presheaf.germ ⊤ x trivial (lineSection K x)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal, line_asIdeal_eq, Ideal.map_span,
      Set.image_singleton, line_germ_eq]
    rfl
  rw [Ring.ordFrac_irreducible hirr]
  rfl

/-- For a closed point `x`, `p_x` has order zero at every `w ≠ x`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_ord_of_ne {x w : L} (hx : x.asIdeal ≠ ⊥) (hw : w ≠ x) :
    Scheme.ord ((L).germToFunctionField ⊤ (lineSection K x)) w = 0 := by
  by_cases hw1 : w.asIdeal = ⊥
  · exact Scheme.ord_eq_zero_of_coheight_neq_one (by rw [line_coheight_of_eq_bot K hw1]; simp) _
  have hmem : w ∈ (L).basicOpen (lineSection K x) := by
    rw [line_mem_basicOpen_iff]
    intro h
    have := x.isPrime
    have hmax : x.asIdeal.IsMaximal := this.isMaximal hx
    have hle : x.asIdeal ≤ w.asIdeal := by
      rw [line_asIdeal_eq, Ideal.span_singleton_le_iff_mem]; exact h
    exact hw (PrimeSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top hle).symm)
  have : Nonempty ((L).basicOpen (lineSection K x)) := ⟨⟨w, hmem⟩⟩
  have hu : IsUnit ((L).presheaf.map (homOfLE le_top).op (lineSection K x) :
      Γ(L, (L).basicOpen (lineSection K x))) :=
    (L).toRingedSpace.isUnit_res_basicOpen (lineSection K x)
  have := Scheme.ord_of_isUnit hu hmem
  convert this using 2
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

open scoped Classical in
/-- A closed point of `𝔸¹` is rationally equivalent to zero: it is `div p_x`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_single_mem_rationalEquivalence {x : L} (hx : x.asIdeal ≠ ⊥) :
    Function.locallyFinsuppWithin.single x (1 : ℤ) ∈ (L).rationalEquivalence 1 := by
  refine AddSubgroup.subset_closure ⟨L, 𝟙 L, inferInstance, inferInstance, inferInstance,
    (L).germToFunctionField ⊤ (lineSection K x), lineFun_ne_zero K hx, ?_, fun w ↦ ?_,
    fun y h ↦ (h y rfl).elim⟩
  · show coheight (genericPoint L) + 1 = ((1 : ℕ) : ℕ∞)
    rw [line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)]
    simp
  · show Function.locallyFinsuppWithin.single x (1 : ℤ) w = _
    rw [Function.locallyFinsuppWithin.single_apply]
    split_ifs with h
    · subst h; exact (line_ord_self K hx).symm
    · exact (line_ord_of_ne K hx h).symm

/-- Evaluation of a cycle at a point.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def evalAt {Y : Scheme.{u}} (y : Y) : AlgebraicCycle Y ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun c ↦ c y) fun _ _ ↦ rfl

/-- Evaluation at a point is evaluation.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
@[simp] theorem evalAt_apply {Y : Scheme.{u}} (y : Y) (c : AlgebraicCycle Y ℤ) :
    evalAt y c = c y := rfl

/-- A point of coheight one of `𝔸¹` is closed.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_asIdeal_ne_bot_of_coheight {x : L} (h : coheight x = 1) : x.asIdeal ≠ ⊥ := by
  intro hx; rw [line_coheight_of_eq_bot K hx] at h; simp at h

open scoped Classical in
/-- Every codimension-one cycle on `𝔸¹` is rationally equivalent to zero.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_cycles_one_le : (L).cycles 1 ≤ (L).rationalEquivalence 1 := by
  intro c hc
  have hfin := (c.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ)
  have hsum : c = ∑ x ∈ hfin.toFinset, c x • Function.locallyFinsuppWithin.single x (1 : ℤ) := by
    refine Function.locallyFinsuppWithin.ext fun y ↦ ?_
    have := map_sum (evalAt y) (fun x ↦ c x • Function.locallyFinsuppWithin.single x (1 : ℤ))
      hfin.toFinset
    simp only [evalAt_apply, map_zsmul, Function.locallyFinsuppWithin.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hy
      exact h (hfin.mem_toFinset.2 ⟨trivial, hy⟩)
  rw [hsum]
  refine AddSubgroup.sum_mem _ fun x hx ↦ AddSubgroup.zsmul_mem _ ?_ _
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_univ, true_and,
    Function.mem_support] at hx
  exact line_single_mem_rationalEquivalence K
    (line_asIdeal_ne_bot_of_coheight K ((show ∀ x, c x ≠ 0 → coheight x = 1 from hc) x hx))

/-- Every cycle of positive codimension on `𝔸¹` is rationally trivial.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_cycles_le {n : ℕ} (hn : n ≠ 0) : (L).cycles n ≤ (L).rationalEquivalence n := by
  rcases eq_or_ne n 1 with rfl | h1
  · exact line_cycles_one_le K
  · rw [line_cycles_eq_bot K (by omega)]; exact bot_le

/-- `CH^n(𝔸¹) = 0` for `n ≠ 0`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_subsingleton_chowGroup {n : ℕ} (hn : n ≠ 0) : Subsingleton ((L).ChowGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h0 (a : (L).ChowGroup n) : a = 0 := by
    induction a using QuotientAddGroup.induction_on with | H c => ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact line_cycles_le K hn c.2
  rw [h0 a, h0 b]

open scoped Classical in
/-- A codimension-zero cycle on `𝔸¹` is a multiple of `[𝔸¹]`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_cycles_zero_eq (c : AlgebraicCycle L ℤ) (hc : c ∈ (L).cycles 0) :
    c = c (genericPoint L) • Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ) := by
  refine Function.locallyFinsuppWithin.ext fun y ↦ ?_
  have := (evalAt y).map_zsmul (c (genericPoint L))
    (Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ))
  simp only [evalAt_apply, Function.locallyFinsuppWithin.single_apply, smul_eq_mul] at this
  rw [this]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]
    by_contra hy
    have h0 := (show ∀ x, c x ≠ 0 → coheight x = 0 from hc) y hy
    rw [line_coheight_eq_height, Ideal.height_eq_zero_iff_eq_bot] at h0
    exact h (line_eq_genericPoint K h0)

/-- The coefficient at the generic point kills rational equivalence.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_chowCoeff_ker (n : ℕ) :
    ((L).rationalEquivalence n).addSubgroupOf ((L).cycles n) ≤
      ((evalAt (genericPoint L)).comp ((L).cycles n).subtype).ker := by
  rintro ⟨c, hc⟩ h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [AddSubgroup.mem_addSubgroupOf, rationalEquivalence_zero_eq_bot] at h
    simp only [AddSubgroup.mem_bot] at h
    subst h; simp
  · simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
      AddSubgroup.coe_subtype, evalAt_apply]
    by_contra hne
    have h0 := (show ∀ x, c x ≠ 0 → coheight x = n from hc) _ hne
    rw [line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)] at h0
    exact hn (by exact_mod_cast h0.symm)

/-- `CH^n(𝔸¹) → ℤ`, the coefficient at the generic point.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def lineChowCoeff (n : ℕ) : (L).ChowGroup n →+ ℤ :=
  QuotientAddGroup.lift _ ((evalAt (genericPoint L)).comp ((L).cycles n).subtype)
    (line_chowCoeff_ker K n)

open scoped Classical in
/-- The fundamental cycle `[𝔸¹] ∈ Z^0(𝔸¹)`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def lineCycle : (L).cycles 0 :=
  ⟨Function.locallyFinsuppWithin.single (genericPoint L) 1, fun x hx ↦ by
    rw [Function.locallyFinsuppWithin.single_apply] at hx
    split_ifs at hx with h
    · rw [h, line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)]; rfl
    · exact (hx rfl).elim⟩

/-- `ℤ → CH^n(𝔸¹)`, `m ↦ m [𝔸¹]` in codimension `0`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def lineChowOf : (n : ℕ) → ℤ →+ (L).ChowGroup n
  | 0 => (QuotientAddGroup.mk' _).comp (zmultiplesHom _ (lineCycle K))
  | _ + 1 => 0

/-- `lineChowCoeff` on a class.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
@[simp] theorem lineChowCoeff_mk (n : ℕ) (c : (L).cycles n) :
    lineChowCoeff K n (QuotientAddGroup.mk c) = (c : AlgebraicCycle L ℤ) (genericPoint L) := rfl

/-- `lineChowOf` inverts `lineChowCoeff`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem lineChowOf_chowCoeff (n : ℕ) (a : (L).ChowGroup n) :
    lineChowOf K n (lineChowCoeff K n a) = a := by
  rcases n with _ | n
  · induction a using QuotientAddGroup.induction_on with | H c => ?_
    refine congrArg _ (Subtype.ext ?_)
    exact (line_cycles_zero_eq K c c.2).symm
  · exact (line_subsingleton_chowGroup K n.succ_ne_zero).elim _ _

open scoped Classical in
/-- `lineChowCoeff` inverts `lineChowOf` in codimension `0`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem lineChowCoeff_chowOf (m : ℤ) : lineChowCoeff K 0 (lineChowOf K 0 m) = m := by
  show (m • Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ)) (genericPoint L) = m
  rw [← evalAt_apply, map_zsmul, evalAt_apply, Function.locallyFinsuppWithin.single_apply,
    if_pos rfl, smul_eq_mul, mul_one]

/-- A closed subscheme of `𝔸¹` meeting the generic point is all of `𝔸¹`: its cycle has
coefficient `1` there.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_fundamentalCycle_eq_one {Y : Scheme.{u}} (i : Y ⟶ L) [IsClosedImmersion i]
    [NoetherianSpace Y] (y : Y) (hy : i y = genericPoint L) :
    i.fundamentalCycle (genericPoint L) = 1 := by
  have hsurj : Function.Surjective i := by
    have hcl : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
    have h := hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 ⟨y, hy⟩)
    rw [genericPoint_closure] at h
    exact fun z ↦ h (Set.mem_univ z)
  have : Surjective i := ⟨hsurj⟩
  have := isIso_of_isClosedImmersion_of_surjective i
  have : Nonempty Y := ⟨y⟩
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  have hg := genericPoint_eq_of_isOpenImmersion i
  have hS : i ⁻¹' {genericPoint L} ∩ genericPoints Y = {genericPoint Y} := by
    rw [genericPoints_eq_singleton]
    exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hg)
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk, hS,
    finsum_mem_singleton]
  rw [show Module.length (Y.presheaf.stalk (genericPoint Y)) (Y.presheaf.stalk (genericPoint Y))
    = 1 from Module.length_eq_one (R := Y.functionField) (M := Y.functionField)]
  rfl

/-- A closed subscheme of `𝔸¹` missing the generic point has coefficient `0` there.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem line_fundamentalCycle_eq_zero {Y : Scheme.{u}} (i : Y ⟶ L) [IsClosedImmersion i]
    [NoetherianSpace Y] (h : ∀ y, i y ≠ genericPoint L) :
    i.fundamentalCycle (genericPoint L) = 0 := by
  have hS : i ⁻¹' {genericPoint L} ∩ genericPoints Y = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ h y hy.1
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk, hS,
    finsum_mem_empty]

/-- The structure morphism `𝔸¹_K ⟶ Spec K`.

Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def lineStr : L ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K[X]))

end Line

/-- The intersection product on the affine line over a field `K`, with Chow ring
`CH^•(𝔸¹_K) = ℤ [𝔸¹]`, concentrated in
codimension `0` (`CH^1(𝔸¹) = 0`: the point `x = V(p)` is `div p`), with unit `[𝔸¹]` and
`[Z] · [W] = [Z ×_{𝔸¹} W]` for smooth closed subschemes meeting properly.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def intersectionProductLine (K : Type u) [Field K] : IntersectionProduct (lineStr K) where
  gcommRing := concentratedGCommRing (lineChowCoeff K) (lineChowOf K) (lineChowOf_chowCoeff K)
    (lineChowCoeff_chowOf K) fun _ hn ↦ line_subsingleton_chowGroup K hn
  one_eq h := by
    show lineChowOf K 0 1 = _
    rw [← lineChowOf_chowCoeff K 0 (QuotientAddGroup.mk _), lineChowCoeff_mk,
      line_fundamentalCycle_eq_one K (𝟙 (Spec (CommRingCat.of K[X])))
        (genericPoint (Spec (CommRingCat.of K[X]))) rfl]
  mul_fundamentalCycle := by
    intro Z W ιZ ιW _ _ _ _ _ _ _ r s hZ hW hZW
    show lineChowOf K (r + s) (lineChowCoeff K r _ * lineChowCoeff K s _) = _
    rcases eq_or_ne (r + s) 0 with h | h
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      rw [← lineChowOf_chowCoeff K _ (QuotientAddGroup.mk ⟨_, hZW⟩)]
      congr 1
      simp only [lineChowCoeff_mk]
      have hcond (p : (pullback ιZ ιW : Scheme.{u})) :
          ιZ (pullback.fst ιZ ιW p) = ιW (pullback.snd ιZ ιW p) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      by_cases hz : ∃ z, ιZ z = genericPoint (Spec (CommRingCat.of K[X]))
      · by_cases hw : ∃ w, ιW w = genericPoint (Spec (CommRingCat.of K[X]))
        · obtain ⟨z, hz⟩ := hz
          obtain ⟨w, hw⟩ := hw
          obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ιZ) (g := ιW)
            z w (hz.trans hw.symm)
          rw [line_fundamentalCycle_eq_one K ιZ z hz, line_fundamentalCycle_eq_one K ιW w hw,
            line_fundamentalCycle_eq_one K (pullback.fst ιZ ιW ≫ ιZ) p
              (by rw [Scheme.Hom.comp_apply, hp, hz]), mul_one]
        · have hw' : ∀ w, ιW w ≠ genericPoint (Spec (CommRingCat.of K[X])) :=
            fun w h ↦ hw ⟨w, h⟩
          rw [line_fundamentalCycle_eq_zero K ιW hw', line_fundamentalCycle_eq_zero K
            (pullback.fst ιZ ιW ≫ ιZ) fun p ↦ by rw [Scheme.Hom.comp_apply, hcond]; exact hw' _,
            mul_zero]
      · have hz' : ∀ z, ιZ z ≠ genericPoint (Spec (CommRingCat.of K[X])) :=
          fun z h ↦ hz ⟨z, h⟩
        rw [line_fundamentalCycle_eq_zero K ιZ hz', line_fundamentalCycle_eq_zero K
          (pullback.fst ιZ ιW ≫ ιZ) fun p ↦ by rw [Scheme.Hom.comp_apply]; exact hz' _, zero_mul]
    · exact (line_subsingleton_chowGroup K h).elim _ _

/-- The declaration at `k = ℚ`, not degenerate: the Chow ring `CH^•(𝔸¹_ℚ)` of this intersection
product has `1 ≠ 0` (its unit `[𝔸¹]` has coefficient `1` at the generic point).
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem one_ne_zero_chowRing : (1 : (intersectionProductLine ℚ).ChowRing) ≠ 0 := by
  intro h
  have h1 := congrArg (fun a : (intersectionProductLine ℚ).ChowRing ↦ lineChowCoeff ℚ 0
    ((show DirectSum ℕ fun r ↦ (Spec (CommRingCat.of ℚ[X])).ChowGroup r from a) 0)) h
  have hone : (show DirectSum ℕ fun r ↦ (Spec (CommRingCat.of ℚ[X])).ChowGroup r from
      (1 : (intersectionProductLine ℚ).ChowRing)) 0 = lineChowOf ℚ 0 1 :=
    DirectSum.of_eq_same _ _
  simp only [hone, lineChowCoeff_chowOf] at h1
  exact one_ne_zero (h1.trans (map_zero _))

/-- The usual assumption fails at `k = ℚ`: `ℚ` is not algebraically closed, since `-1` is not
a square in `ℚ`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  linarith [mul_self_nonneg z]

/-- The widening, both facts at one instance: the affine line over `ℚ` carries an intersection
product whose Chow ring is not the zero ring, while `ℚ` is excluded by the usual standing
assumption (`k` algebraically closed).
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
theorem widening : Nonempty (IntersectionProduct (lineStr ℚ)) ∧
    (1 : (intersectionProductLine ℚ).ChowRing) ≠ 0 ∧ ¬ IsAlgClosed ℚ :=
  ⟨⟨intersectionProductLine ℚ⟩, one_ne_zero_chowRing, not_isAlgClosed_rat⟩

end AlgebraicGeometry.ChowRingWidening
