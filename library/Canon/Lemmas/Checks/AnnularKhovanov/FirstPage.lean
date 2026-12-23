/-
The spectral sequence of the annular filtration: its first page and its limit.
-/
import Canon.Lemmas.Homology.PageHomology
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.Incidence

/-!
# The spectral sequence from sutured annular homology to Khovanov homology

The Khovanov complex of a diagram on the annulus is filtered by the annular grading.  The spectral
sequence of this filtration converges to Khovanov homology, and its first page is sutured annular
Khovanov homology.

## Main results

* `Checks.AnnularGrading.converges_annularStep`: the spectral sequence converges to Khovanov
  homology.
* `Checks.AnnularGrading.exists_page_one_equiv`: the terms of its first page are the parts of
  sutured annular homology of one annular degree.
* `Checks.AnnularGrading.nonempty_page_one_equiv_skh`: its first page is sutured annular homology.
-/

namespace Checks.AnnularGrading

open Diagram KhovanovB Cancellation FilteredComplex DirectSum

universe u

variable (R : Type u) [CommRing R] (A : AnnularPD)

/-- The annular filtration, written as a decreasing one. -/
def annularStep (p : ℤ) : Submodule R (EnhancedState A.toPD → R) := annularFiltration R A (-p)

/-- The term in filtration degree `p` of the page `r` of the spectral sequence of the annular
filtration. -/
abbrev annularPage (r p : ℤ) : Type u :=
  page (differential R A.toPD) (differential R A.toPD) (annularStep R A) (annularStep R A)
    (annularStep R A) r p

variable {R A}

/-- The steps of the filtration decrease. -/
theorem annularStep_succ_le (p : ℤ) : annularStep R A (p + 1) ≤ annularStep R A p :=
  monotone_annularFiltration A (by omega)

/-- The Khovanov differential respects the filtration. -/
theorem annularStep_le_comap (p : ℤ) :
    annularStep R A p ≤ (annularStep R A p).comap (differential R A.toPD) :=
  fun _ hf => differential_mem_annularFiltration A R hf

/-- A chain lies in the step `p` when its generators have annular grading at most `-p`. -/
theorem mem_annularStep_iff {p : ℤ} {f : EnhancedState A.toPD → R} :
    f ∈ annularStep R A p ↔ ∀ x, f x ≠ 0 → kDegree A x ≤ -p :=
  mem_annularFiltration_iff A

variable (R A) in
/-- **The spectral sequence of the annular filtration converges to Khovanov homology.** -/
theorem converges_annularStep :
    Converges (differential R A.toPD) (differential R A.toPD) (annularStep R A) (annularStep R A)
      (annularStep R A) := by
  obtain ⟨a, b, ha, hb⟩ := exists_bounds_annularFiltration A R
  have htop : annularStep R A (-b) = ⊤ := hb _ (by omega)
  refine converges_of_bounded _ _ _ _ _ (differential_comp_differential R A.toPD.isPlanar)
    annularStep_succ_le annularStep_succ_le annularStep_succ_le annularStep_le_comap
    annularStep_le_comap (p₀ := -b) (p₁ := 1 - a)
    (fun p hp => (hb _ (by omega)).trans htop.symm) (ha _ (by omega)) fun p => ?_
  rw [htop, Submodule.map_top]
  exact inf_le_right

/-- On chains of one annular degree the sutured differential is the part of that degree of the
Khovanov differential. -/
theorem restrictTo_differential_of_supportedIn {k : ℤ} {f : EnhancedState A.toPD → R}
    (hf : SupportedIn (kDegree A) k f) :
    restrictTo (kDegree A) k (differential R A.toPD f) = annularDifferential R A f := by
  funext y
  rw [restrictTo_apply, annularDifferential, kComponent, differential, Matrix.vecMulLinear_apply,
    Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct]
  by_cases hy : kDegree A y = k
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : f x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [Matrix.of_apply, Matrix.of_apply, if_pos (by rw [hy, hf x hx, add_zero])]
      rfl
  · rw [if_neg hy]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    by_cases hx : f x = 0
    · rw [hx, zero_mul]
    · rw [Matrix.of_apply, if_neg (by rw [hf x hx, add_zero]; exact hy), mul_zero]

/-- The part of the lowest step of a chain vanishes exactly when the chain lies in the next step. -/
theorem restrictTo_eq_zero_iff {p : ℤ} {f : EnhancedState A.toPD → R} (hf : f ∈ annularStep R A p) :
    restrictTo (kDegree A) (-p) f = 0 ↔ f ∈ annularStep R A (p + 1) := by
  rw [mem_annularStep_iff] at hf ⊢
  refine ⟨fun h x hx => ?_, fun h => funext fun x => ?_⟩
  · have h1 := hf x hx
    have h2 : kDegree A x ≠ -p := fun h3 => hx (by
      simpa [restrictTo_apply, h3] using congrFun h x)
    omega
  · rw [restrictTo_apply]
    split_ifs with h1
    · by_contra h2
      have := h x h2
      omega
    · rfl

/-- The part of the lowest step of the image of a chain under the Khovanov differential is the image
of the part of the lowest step under the sutured differential. -/
theorem restrictTo_differential {p : ℤ} {f : EnhancedState A.toPD → R}
    (hf : f ∈ annularStep R A p) :
    restrictTo (kDegree A) (-p) (differential R A.toPD f) =
      annularDifferential R A (restrictTo (kDegree A) (-p) f) := by
  have hsup := supportedIn_restrictTo (kDegree A) (-p) f
  have hmem : f - restrictTo (kDegree A) (-p) f ∈ annularStep R A (p + 1) := by
    refine (restrictTo_eq_zero_iff (sub_mem hf (mem_annularStep_iff.2 fun x hx =>
      (hsup x hx).le))).1 ?_
    rw [map_sub, restrictTo_of_supportedIn hsup, if_pos rfl, sub_self]
  rw [← restrictTo_differential_of_supportedIn hsup, ← sub_eq_zero, ← map_sub, ← map_sub,
    restrictTo_eq_zero_iff (annularStep_succ_le p (annularStep_le_comap (p + 1) hmem))]
  exact annularStep_le_comap (p + 1) hmem

/-- The part of the lowest step of an element of `Z₁` is a cycle of the sutured differential. -/
theorem restrictTo_mem_ker {p : ℤ} (z : ↥(cycles (differential R A.toPD) (annularStep R A)
    (annularStep R A) 1 p)) :
    restrictTo (kDegree A) (-p) (z : EnhancedState A.toPD → R) ∈
      LinearMap.ker (annularDifferential R A) := by
  rw [LinearMap.mem_ker, ← restrictTo_differential z.2.1,
    restrictTo_eq_zero_iff (annularStep_le_comap p z.2.1)]
  exact z.2.2

variable (R A) in
/-- The class in sutured annular homology of the part of the lowest step of an element of `Z₁`. -/
def leadingClass (p : ℤ) : ↥(cycles (differential R A.toPD) (annularStep R A) (annularStep R A) 1 p)
    →ₗ[R] SKh R A :=
  SKh.class R A ∘ₗ ((restrictTo (kDegree A) (-p)).domRestrict _).codRestrict _ restrictTo_mem_ker

/-- The classes of the parts of the lowest step are those of the cycles of one annular degree. -/
theorem range_leadingClass (p : ℤ) :
    LinearMap.range (leadingClass R A p) = skhWeightPiece R A (-p) := by
  rw [skhWeightPiece_eq_classesIn]
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨z, rfl⟩
    exact mem_classesIn_iff.2 ⟨_, supportedIn_restrictTo (kDegree A) (-p) z.1, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := mem_classesIn_iff.1 hc
    have hmem : (z : EnhancedState A.toPD → R) ∈ annularStep R A p :=
      mem_annularStep_iff.2 fun x hx => (hz x hx).le
    have hres : restrictTo (kDegree A) (-p) (z : EnhancedState A.toPD → R) = z := by
      rw [restrictTo_of_supportedIn hz, if_pos rfl]
    refine ⟨⟨z, hmem, ?_⟩, congrArg (SKh.class R A) (Subtype.ext hres)⟩
    change differential R A.toPD z ∈ annularStep R A (p + 1)
    rw [← restrictTo_eq_zero_iff (annularStep_le_comap p hmem), restrictTo_differential hmem, hres]
    exact z.2

/-- The elements by which the first page divides. -/
theorem mem_boundaries_one_iff {p : ℤ} {f : EnhancedState A.toPD → R} :
    f ∈ boundaries (differential R A.toPD) (differential R A.toPD) (annularStep R A)
        (annularStep R A) (annularStep R A) 1 p ↔
      ∃ v ∈ annularStep R A p, f - differential R A.toPD v ∈ annularStep R A (p + 1) := by
  have hcycles : ∀ q, cycles (differential R A.toPD) (annularStep R A) (annularStep R A) (1 - 1) q =
      annularStep R A q := fun q => by
    rw [cycles, sub_self, add_zero, inf_eq_left]
    exact annularStep_le_comap q
  rw [boundaries, hcycles, hcycles, sub_add_cancel, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨v, hv, hu⟩
    exact ⟨_, hu, _, ⟨v, hv, rfl⟩, sub_add_cancel _ _⟩

/-- The class of the part of the lowest step vanishes exactly for the elements by which the first
page divides. -/
theorem ker_leadingClass (p : ℤ) :
    LinearMap.ker (leadingClass R A p) =
      (boundaries (differential R A.toPD) (differential R A.toPD) (annularStep R A)
        (annularStep R A) (annularStep R A) 1 p).submoduleOf _ := by
  ext z
  have hz : leadingClass R A p z = 0 ↔
      restrictTo (kDegree A) (-p) (z : EnhancedState A.toPD → R) ∈
        LinearMap.range (annularDifferential R A) := Submodule.Quotient.mk_eq_zero _
  have hd := fun k f => annularDifferential_supportedIn_kDegree A R k (f := f)
  rw [LinearMap.mem_ker, hz, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    mem_boundaries_one_iff]
  constructor
  · rintro ⟨w, hw⟩
    have hsup := supportedIn_restrictTo (kDegree A) (-p) w
    have hmem : restrictTo (kDegree A) (-p) w ∈ annularStep R A p :=
      mem_annularStep_iff.2 fun x hx => (hsup x hx).le
    refine ⟨_, hmem, (restrictTo_eq_zero_iff (sub_mem z.2.1 (annularStep_le_comap p hmem))).1 ?_⟩
    rw [map_sub, restrictTo_differential_of_supportedIn hsup,
      ← restrictTo_comp_of_mapsTo (σ := id) Function.injective_id hd, hw, id,
      restrictTo_of_supportedIn (supportedIn_restrictTo (kDegree A) (-p) z.1), if_pos rfl, sub_self]
  · rintro ⟨v, hv, hu⟩
    refine ⟨restrictTo (kDegree A) (-p) v, ?_⟩
    rw [← restrictTo_differential hv, ← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, neg_sub]
    exact (restrictTo_eq_zero_iff (annularStep_succ_le p hu)).2 hu

variable (R A) in
/-- **The first page of the spectral sequence of the annular filtration is sutured annular Khovanov
homology**: its term in filtration degree `p` is the part of annular degree `-p`, and the class of a
chain on the page corresponds to the class of the part of that degree of the chain. -/
theorem exists_page_one_equiv (p : ℤ) :
    ∃ e : annularPage R A 1 p ≃ₗ[R] skhWeightPiece R A (-p),
      ∀ z, (e (Submodule.Quotient.mk z) : SKh R A) = leadingClass R A p z :=
  ⟨(Submodule.quotEquivOfEq _ _ (ker_leadingClass p).symm).trans
    ((leadingClass R A p).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_leadingClass p))),
    fun _ => rfl⟩

variable (R A) in
/-- The first page, all its terms together, is sutured annular Khovanov homology. -/
theorem nonempty_page_one_equiv_skh : Nonempty ((⨁ p, annularPage R A 1 p) ≃ₗ[R] SKh R A) :=
  ⟨(DirectSum.congrLinearEquiv fun p => (exists_page_one_equiv R A p).choose).trans
    ((DirectSum.lequivCongrLeft R (Equiv.neg ℤ)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_skhWeightPiece A R)))⟩

end Checks.AnnularGrading
