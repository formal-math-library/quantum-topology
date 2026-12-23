/-
The sheets of the pants centre and its cohomology of degree two.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.CoverPrimitive
import Canon.Lemmas.CassonGordon.Gadget.PantsCentre
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The sheets of the pants centre

Over a contractible open subset of the plane without `0` and `1` the centre is a disjoint union of
sheets, one for each root of unity, each the product of the subset with the line.  The plane
without `0` and `1` is covered by the two open half planes and three vertical strips, so cocycles
of degree two on the centre are coboundaries.

## Main definitions and results

* `AlgebraicTopology.exists_primitive_of_contractibleSpace`.
* `CassonGordon.PantsCentre.exists_root`: a root over a contractible set.
* `CassonGordon.PantsCentre.sheet`, `sheetHomeomorph`, `exists_primitive_over`.
* `CassonGordon.PantsCentre.exists_primitive_two`: there is no cohomology of degree two.
-/

open Set Function Topology AlgebraicTopology
open Knot.CassonGordon.SquareSurface (pairEquiv)

noncomputable section

namespace AlgebraicTopology

/-- **Cocycles of positive degree are exact on a contractible set.** -/
theorem exists_primitive_of_contractibleSpace {X : Type} [TopologicalSpace X] {S : Set X}
    [ContractibleSpace ↥S] {k : ℕ} {φ : singularCochain X ℚ (k + 1)}
    (hφ : IsVanishingOn (singularCoboundary ℚ X ℚ (k + 1) φ) S) :
    ∃ a, IsVanishingOn (φ - singularCoboundary ℚ X ℚ k a) S := by
  obtain ⟨x₀, hx₀⟩ := id_nullhomotopic ↥S
  let i : C(PUnit, ↥S) := ContinuousMap.const _ x₀
  have hz : singularCochainMap ℚ ℚ (k + 1) ((subsetInclusion S).comp i) φ ∈
      singularCocyclesB ℚ PUnit ℚ (k + 1) := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary,
      singularCochainMap_comp, LinearMap.comp_apply,
      (isVanishingOn_iff_restriction_eq_zero (R := ℚ) _).1 hφ, map_zero]
  obtain ⟨b, hb⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    ((subsingleton_singularCohomology_of_subsingleton (R := ℚ) (X := PUnit) (A := ℚ)
      k.succ_ne_zero).elim (Submodule.Quotient.mk ⟨_, hz⟩) 0))
  exact exists_primitive_of_homotopy i (ContinuousMap.const _ PUnit.unit) hx₀.symm hφ hb.symm

end AlgebraicTopology

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} {a b : ℤ} {D : Set ℂ} {s : ℂ → ℂ}

/-- **A root over a contractible open set without `0` and `1`.** -/
theorem exists_root [NeZero n] (a b : ℤ) [ContractibleSpace ↥D] (hDo : IsOpen D)
    (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) :
    ∃ s : ℂ → ℂ, ContinuousOn s D ∧ ∀ z ∈ D, s z ^ n = pantsFunction a b z := by
  obtain ⟨z₀, hz₀⟩ : Nonempty ↥D := inferInstance
  have : LocallyPathConnectedSpace ↥D := hDo.locallyPathConnectedSpace
  let f : C(↥D, ℂ) := ⟨fun z => pantsFunction a b z, continuous_iff_continuousAt.2 fun z =>
    (continuousAt_subtype_val.zpow₀ a (.inl (h₀ _ z.2).1)).mul
      ((continuousAt_subtype_val.sub continuousAt_const).zpow₀ b
        (.inl (sub_ne_zero.2 (h₀ _ z.2).2)))⟩
  obtain ⟨e₀, he₀⟩ := IsAlgClosed.exists_pow_nat_eq (f ⟨z₀, hz₀⟩)
    (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMapOn_npow n (Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℂ) ≠ 0)
    ).existsUnique_continuousMap_lifts f (a₀ := ⟨z₀, hz₀⟩) (e₀ := e₀) he₀
      fun z => pantsFunction_ne_zero (h₀ _ z.2).1 (h₀ _ z.2).2
  classical
  refine ⟨fun z => if h : z ∈ D then F ⟨z, h⟩ else 0, ?_, fun z hz => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    simp only [domRestrict_def, Subtype.coe_prop, dite_true, Subtype.coe_eta]
    exact F.continuous
  · simp only [dif_pos hz]
    exact congrFun hF ⟨z, hz⟩

/-- The sheet of `g` over `D`. -/
def sheet (D : Set ℂ) (s : ℂ → ℂ) (g : rootsOfUnity n ℂ) : Set (PantsCentre n a b) :=
  {p | p.x ∈ D ∧ p.root = ((g : ℂˣ) : ℂ) * s p.x}

variable [NeZero n]

theorem ne_zero_of_pow_eq (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z) {z : ℂ} (hz : z ∈ D) : s z ≠ 0 := fun h =>
  pantsFunction_ne_zero (h₀ z hz).1 (h₀ z hz).2
    ((hs z hz).symm.trans (by rw [h, zero_pow (NeZero.ne n)]))

/-- The sheets are open. -/
theorem isOpen_sheet (hDo : IsOpen D) (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) (hsc : ContinuousOn s D)
    (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z) (g : rootsOfUnity n ℂ) :
    IsOpen (sheet (a := a) (b := b) D s g) := by
  let F : Set ℂ := {r | r ^ n = 1 ∧ r ≠ ((g : ℂˣ) : ℂ)}
  have hF : IsClosed F :=
    ((Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun r hr => by
      simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero (NeZero.ne n))] using hr.1).isClosed
  have hs0 : ∀ p : PantsCentre n a b, p.x ∈ D → s p.x ≠ 0 := fun p hp =>
    ne_zero_of_pow_eq h₀ hs hp
  have e : sheet (a := a) (b := b) D s g = x ⁻¹' D ∩ (fun p => p.root / s p.x) ⁻¹' Fᶜ := by
    ext p
    refine ⟨fun ⟨hx, hy⟩ => ⟨hx, fun h => h.2 ?_⟩, fun ⟨hx, hy⟩ => ⟨hx, ?_⟩⟩
    · show p.root / s p.x = _
      rw [hy, mul_div_cancel_right₀ _ (hs0 p hx)]
    · have h1 : (p.root / s p.x) ^ n = 1 := by
        rw [div_pow, hs _ hx, p.root_pow]
        exact div_self (pantsFunction_ne_zero p.x_ne_zero p.x_ne_one)
      exact (div_eq_iff (hs0 p hx)).1 (by_contra fun h => hy ⟨h1, h⟩)
  rw [e]
  exact (continuous_root.continuousOn.div (hsc.comp continuous_x.continuousOn (mapsTo_preimage _ _))
    hs0).isOpen_inter_preimage (hDo.preimage continuous_x) hF.isOpen_compl

/-- Different sheets are disjoint. -/
theorem disjoint_sheet (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z) {g g' : rootsOfUnity n ℂ} (hg : g ≠ g') :
    Disjoint (sheet (a := a) (b := b) D s g) (sheet D s g') :=
  Set.disjoint_left.2 fun _ hp hp' => hg (Subtype.ext (Units.ext
    (mul_right_cancel₀ (ne_zero_of_pow_eq h₀ hs hp.1) (hp.2.symm.trans hp'.2))))

/-- The sheets fill the part over `D`. -/
theorem iUnion_sheet (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z) :
    ⋃ g : rootsOfUnity n ℂ, sheet (a := a) (b := b) D s g = x ⁻¹' D := by
  ext p
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨g, hg⟩ := mem_iUnion.1 hp
    exact hg.1
  · refine mem_iUnion.2 ⟨rootsOfUnity.mkOfPowEq (p.root / s p.x) ?_, hp, ?_⟩
    · rw [div_pow, hs _ hp, p.root_pow]
      exact div_self (pantsFunction_ne_zero p.x_ne_zero p.x_ne_one)
    · rw [rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ (ne_zero_of_pow_eq h₀ hs hp)]

omit [NeZero n] in
/-- A sheet is the product of `D` and the line. -/
def sheetHomeomorph (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) (hsc : ContinuousOn s D)
    (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z) (g : rootsOfUnity n ℂ) :
    ↥(D ×ˢ (univ : Set ℂ)) ≃ₜ ↥(sheet (a := a) (b := b) D s g) where
  toFun q := ⟨mk q.1.1 q.1.2 (((g : ℂˣ) : ℂ) * s q.1.1) (h₀ _ q.2.1).1 (h₀ _ q.2.1).2
    (by rw [mul_pow, hs _ q.2.1, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n (g : ℂˣ)).1 g.2,
      Units.val_one, one_mul]), by simpa [sheet] using q.2.1⟩
  invFun p := ⟨(p.1.x, p.1.fibre), p.2.1, mem_univ _⟩
  left_inv q := by simp
  right_inv p := Subtype.ext (ext (by simp) (by simp) (by simpa using p.2.2.symm))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    exact (pairEquiv.continuous.comp continuous_subtype_val).prodMk
      (continuous_const.mul (hsc.comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun q => q.2.1))
  continuous_invFun :=
    ((continuous_x.comp continuous_subtype_val).prodMk
      (continuous_fibre.comp continuous_subtype_val)).subtype_mk _

omit [NeZero n] in
/-- A sheet over a contractible set is contractible. -/
theorem contractibleSpace_sheet [ContractibleSpace ↥D] (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hsc : ContinuousOn s D) (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z)
    (g : rootsOfUnity n ℂ) : ContractibleSpace ↥(sheet (a := a) (b := b) D s g) := by
  have : ContractibleSpace ↥(univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
  have : ContractibleSpace ↥(D ×ˢ (univ : Set ℂ)) :=
    (Homeomorph.Set.prod D univ).contractibleSpace
  exact (sheetHomeomorph h₀ hsc hs g).symm.contractibleSpace

/-- **Over a contractible open set without `0` and `1` cocycles of positive degree are exact.** -/
theorem exists_primitive_over [ContractibleSpace ↥D] (hDo : IsOpen D)
    (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) {k : ℕ} {φ : singularCochain (PantsCentre n a b) ℚ (k + 1)}
    (hφ : IsVanishingOn (singularCoboundary ℚ _ ℚ (k + 1) φ) (x ⁻¹' D)) :
    ∃ c, IsVanishingOn (φ - singularCoboundary ℚ _ ℚ k c) (x ⁻¹' D) := by
  obtain ⟨s, hsc, hs⟩ := exists_root (n := n) a b hDo h₀
  rw [← iUnion_sheet h₀ hs] at hφ ⊢
  exact exists_primitive_iUnion (isOpen_sheet hDo h₀ hsc hs)
    (fun g g' hg => disjoint_sheet h₀ hs hg) hφ fun g =>
      have := contractibleSpace_sheet h₀ hsc hs g
      exists_primitive_of_contractibleSpace (hφ.mono (subset_iUnion _ g))

/-- The two open half planes. -/
def half : Fin 2 → Set ℂ := ![{z | 0 < z.im}, {z | z.im < 0}]

/-- The three strips. -/
def strip : Fin 3 → Set ℂ := ![{z | z.re < 0}, {z | 0 < z.re ∧ z.re < 1}, {z | 1 < z.re}]

theorem convex_half (i : Fin 2) : Convex ℝ (half i) := by
  fin_cases i
  exacts [convex_halfSpace_im_gt 0, convex_halfSpace_im_lt 0]

theorem isOpen_half (i : Fin 2) : IsOpen (half i) := by
  fin_cases i
  exacts [isOpen_lt continuous_const Complex.continuous_im,
    isOpen_lt Complex.continuous_im continuous_const]

theorem convex_strip (j : Fin 3) : Convex ℝ (strip j) := by
  fin_cases j
  exacts [convex_halfSpace_re_lt 0, (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1),
    convex_halfSpace_re_gt 1]

theorem isOpen_strip (j : Fin 3) : IsOpen (strip j) := by
  fin_cases j
  exacts [isOpen_lt Complex.continuous_re continuous_const,
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const),
    isOpen_lt continuous_const Complex.continuous_re]

theorem half_ne {i : Fin 2} {z : ℂ} (hz : z ∈ half i) : z ≠ 0 ∧ z ≠ 1 := by
  constructor <;> rintro rfl <;> fin_cases i <;> simp [half] at hz

theorem strip_ne {j : Fin 3} {z : ℂ} (hz : z ∈ strip j) : z ≠ 0 ∧ z ≠ 1 := by
  constructor <;> rintro rfl <;> fin_cases j <;> norm_num [strip] at hz

theorem disjoint_half : Pairwise (onFun Disjoint half) := by
  intro i j hij
  refine Set.disjoint_left.2 fun z h h' => ?_
  fin_cases i <;> fin_cases j <;> simp [half] at h h' hij ⊢ <;> linarith

theorem disjoint_strip : Pairwise (onFun Disjoint strip) := by
  intro i j hij
  refine Set.disjoint_left.2 fun z h h' => ?_
  fin_cases i <;> fin_cases j <;> simp [strip] at h h' hij ⊢ <;> linarith [h, h']

theorem half_inter_strip_nonempty (i : Fin 2) (j : Fin 3) : (half i ∩ strip j).Nonempty := by
  refine ⟨⟨![-1, 1 / 2, 2] j, ![1, -1] i⟩, ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [half, strip]

theorem contractibleSpace_half (i : Fin 2) : ContractibleSpace ↥(half i) :=
  (convex_half i).contractibleSpace ((half_inter_strip_nonempty i 0).mono inter_subset_left)

theorem contractibleSpace_strip (j : Fin 3) : ContractibleSpace ↥(strip j) :=
  (convex_strip j).contractibleSpace ((half_inter_strip_nonempty 0 j).mono inter_subset_right)

theorem contractibleSpace_half_inter_strip (i : Fin 2) (j : Fin 3) :
    ContractibleSpace ↥(half i ∩ strip j) :=
  ((convex_half i).inter (convex_strip j)).contractibleSpace (half_inter_strip_nonempty i j)

omit [NeZero n] in
theorem cover_half_strip :
    (⋃ i, x ⁻¹' half i) ∪ (⋃ j, x ⁻¹' strip j) = (univ : Set (PantsCentre n a b)) := by
  refine eq_univ_of_forall fun p => ?_
  rcases lt_trichotomy p.x.im 0 with h | h | h
  · exact Or.inl (mem_iUnion.2 ⟨1, h⟩)
  · refine Or.inr ?_
    have h0 : p.x.re ≠ 0 := fun e => p.x_ne_zero (Complex.ext e h)
    have h1 : p.x.re ≠ 1 := fun e => p.x_ne_one (Complex.ext e h)
    rcases lt_or_gt_of_ne h0 with e | e
    · exact mem_iUnion.2 ⟨0, e⟩
    rcases lt_or_gt_of_ne h1 with e' | e'
    · exact mem_iUnion.2 ⟨1, e, e'⟩
    · exact mem_iUnion.2 ⟨2, e'⟩
  · exact Or.inl (mem_iUnion.2 ⟨0, h⟩)

/-- **The centre has no cohomology of degree two.** -/
theorem exists_primitive_two {φ : singularCochain (PantsCentre n a b) ℚ 2}
    (hφ : IsVanishingOn (singularCoboundary ℚ _ ℚ 2 φ) univ) :
    ∃ c, IsVanishingOn (φ - singularCoboundary ℚ _ ℚ 1 c) univ := by
  have hoH : ∀ i, IsOpen (x (n := n) (a := a) (b := b) ⁻¹' half i) := fun i =>
    (isOpen_half i).preimage continuous_x
  have hoS : ∀ j, IsOpen (x (n := n) (a := a) (b := b) ⁻¹' strip j) := fun j =>
    (isOpen_strip j).preimage continuous_x
  obtain ⟨u, hu⟩ := exists_primitive_iUnion (s := fun i => x ⁻¹' half i) hoH
    (fun i j h => (disjoint_half h).preimage x) (hφ.mono (subset_univ _)) fun i =>
      have := contractibleSpace_half i
      exists_primitive_over (isOpen_half i) (fun _ h => half_ne h)
        (hφ.mono (subset_univ _))
  obtain ⟨v, hv⟩ := exists_primitive_iUnion (s := fun j => x ⁻¹' strip j) hoS
    (fun i j h => (disjoint_strip h).preimage x) (hφ.mono (subset_univ _)) fun j =>
      have := contractibleSpace_strip j
      exists_primitive_over (isOpen_strip j) (fun _ h => strip_ne h)
        (hφ.mono (subset_univ _))
  let t : Fin 2 × Fin 3 → Set (PantsCentre n a b) := fun q => x ⁻¹' (half q.1 ∩ strip q.2)
  have htd : Pairwise (onFun Disjoint t) := fun q q' hq => by
    refine Disjoint.preimage x ?_
    by_cases h : q.1 = q'.1
    · exact (disjoint_strip fun h' => hq (Prod.ext h h')).mono inter_subset_right inter_subset_right
    · exact (disjoint_half h).mono inter_subset_left inter_subset_left
  have htU : ⋃ q, t q = (⋃ i, x ⁻¹' half i) ∩ ⋃ j, x ⁻¹' strip j := by
    ext p
    simp only [t, mem_iUnion, mem_preimage, mem_inter_iff, Prod.exists]
    constructor
    · rintro ⟨i, j, hi, hj⟩
      exact ⟨⟨i, hi⟩, j, hj⟩
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      exact ⟨i, j, hi, hj⟩
  have hd : IsVanishingOn (singularCoboundary ℚ _ ℚ 1 (u - v)) (⋃ q, t q) := by
    rw [htU]
    have h := (hv.mono inter_subset_right).sub (hu.mono inter_subset_left)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at h
  obtain ⟨w, hw⟩ := exists_primitive_iUnion (s := t)
    (fun q => ((isOpen_half q.1).inter (isOpen_strip q.2)).preimage continuous_x) htd hd fun q =>
      have := contractibleSpace_half_inter_strip q.1 q.2
      exists_primitive_over
        ((isOpen_half q.1).inter (isOpen_strip q.2)) (fun _ h => half_ne h.1)
        (hd.mono (subset_iUnion t q))
  rw [htU] at hw
  obtain ⟨c, hc, -, -⟩ := exists_primitive_union (isOpen_iUnion hoH) (isOpen_iUnion hoS)
    (hφ.mono (subset_univ _)) hu (b := v + singularCoboundary ℚ _ ℚ 0 w)
    (by rwa [map_add, singularCoboundary_sq_apply, add_zero])
    (by rwa [← sub_sub])
  rw [cover_half_strip] at hc
  exact ⟨c, hc⟩

end PantsCentre

end CassonGordon
