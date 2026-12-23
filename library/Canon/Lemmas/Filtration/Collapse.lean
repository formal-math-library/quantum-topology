/-
When the spectral sequence of a filtered differential module collapses.
-/
import Canon.Lemmas.Filtration.Basic
import Canon.Lemmas.Homology.PageHomology

/-!
# The page at which a spectral sequence collapses

Let `(M, d)` be a differential module with a decreasing filtration `F`.  Say that `d` has boundary
depth at most `b` for `F` when every boundary in `F q` is the image of an element of `F (q - b)`.
Then the differentials `d_r` of the spectral sequence vanish for all `r > b`, and the bound is easy
to carry along: it is kept by filtered homotopy equivalences, it grows by at most `k` when the
filtration is moved by at most `k`, and it is zero for a differential that is homogeneous for a
grading.

## Main results

* `FilteredComplex.HasBoundaryDepth.pageDifferential_eq_zero`: the collapse past the depth.
* `FilteredComplex.HasBoundaryDepth.of_homotopy`: filtered homotopy equivalences.
* `FilteredComplex.HasBoundaryDepth.of_shift`: change of the filtration.
* `FilteredComplex.hasBoundaryDepth_zero_of_graded`: a homogeneous differential.
* `FilteredComplex.nonempty_page_equiv_grHomology`: past the depth the pages are the graded
  pieces of the homology.
-/

namespace FilteredComplex

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {d : M →ₗ[R] M} {F : ℤ → Submodule R M} {d' : M' →ₗ[R] M'} {F' : ℤ → Submodule R M'}

/-- The boundary depth of `d` for the decreasing filtration `F` is at most `b`: every boundary
that lies in `F q` is the image of an element of `F (q - b)`. -/
def HasBoundaryDepth (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (b : ℤ) : Prop :=
  ∀ q : ℤ, F q ⊓ LinearMap.range d ≤ (F (q - b)).map d

/-- The differentials of the pages past the boundary depth vanish. -/
theorem HasBoundaryDepth.pageDifferential_eq_zero {b r : ℤ} (h : HasBoundaryDepth d F b)
    (hF : Antitone F) (hd : d ∘ₗ d = 0) (hr : b < r) (p : ℤ) :
    pageDifferential d d d F F F F hd hd r p = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [pageDifferential_mk, LinearMap.zero_apply, page_mk_eq_zero, coe_cyclesMap]
  obtain ⟨u, hu, huz⟩ := h (p + r) ⟨(mem_cycles.mp z.2).2, LinearMap.mem_range_self d _⟩
  refine Submodule.mem_sup_right ⟨u, mem_cycles.mpr ⟨hF (by omega) hu, ?_⟩, huz⟩
  rw [huz]
  exact hF (by omega) (mem_cycles.mp z.2).2

/-- The boundary depth is carried along chain maps in both directions that respect the
filtrations, when their composite on one side is homotopic to the identity by a homotopy that
respects the filtration. -/
theorem HasBoundaryDepth.of_homotopy {b : ℤ} (h : HasBoundaryDepth d' F' b) (hb : 0 ≤ b)
    (hd : d ∘ₗ d = 0) (hF : Antitone F) (f : M →ₗ[R] M') (g : M' →ₗ[R] M) (k : M →ₗ[R] M)
    (hf : f ∘ₗ d = d' ∘ₗ f) (hg : g ∘ₗ d' = d ∘ₗ g)
    (hgf : g ∘ₗ f = LinearMap.id - d ∘ₗ k - k ∘ₗ d)
    (hfF : ∀ n, ∀ x ∈ F n, f x ∈ F' n) (hgF : ∀ n, ∀ x ∈ F' n, g x ∈ F n)
    (hkF : ∀ n, ∀ x ∈ F n, k x ∈ F n) : HasBoundaryDepth d F b := by
  rintro q y ⟨hy, x, rfl⟩
  obtain ⟨u, hu, hux⟩ := h q
    ⟨hfF q _ hy, ⟨f x, (LinearMap.congr_fun hf x).symm⟩⟩
  refine ⟨g u + k (d x), add_mem (hgF _ u hu) (hF (by omega) (hkF _ _ hy)), ?_⟩
  have e1 : d (g u) = g (f (d x)) := by
    rw [← LinearMap.comp_apply d g, ← hg, LinearMap.comp_apply, hux]
  have e2 := LinearMap.congr_fun hgf (d x)
  have e3 : d (d x) = 0 := LinearMap.congr_fun hd x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, e3, map_zero,
    sub_zero] at e2
  rw [map_add, e1, e2, sub_add_cancel]

/-- A linear equivalence that commutes with the differentials and carries one filtration onto
the other keeps the boundary depth. -/
theorem HasBoundaryDepth.of_linearEquiv {b : ℤ} (h : HasBoundaryDepth d' F' b) (e : M ≃ₗ[R] M')
    (he : ∀ x, e (d x) = d' (e x)) (hF : ∀ n x, x ∈ F n ↔ e x ∈ F' n) :
    HasBoundaryDepth d F b := by
  rintro q y ⟨hy, x, rfl⟩
  obtain ⟨u, hu, hux⟩ := h q ⟨(hF q _).1 hy, ⟨e x, (he x).symm⟩⟩
  refine ⟨e.symm u, (hF _ _).2 (by simpa using hu), e.injective ?_⟩
  rw [he, e.apply_symm_apply, hux]

/-- **Change of filtration.** If the filtrations `F` and `F'` of one differential module satisfy
`F q ≤ F' (q + a)` and `F' q ≤ F (q - c)` for all `q`, a bound `b` for the boundary depth for
`F'` gives the bound `b + c - a` for `F`. -/
theorem HasBoundaryDepth.of_shift {G : ℤ → Submodule R M} {a b c : ℤ}
    (h : HasBoundaryDepth d G b) (h1 : ∀ q, F q ≤ G (q + a)) (h2 : ∀ q, G q ≤ F (q - c)) :
    HasBoundaryDepth d F (b + c - a) := by
  rintro q y ⟨hy, hy'⟩
  obtain ⟨u, hu, rfl⟩ := h (q + a) ⟨h1 q hy, hy'⟩
  refine ⟨u, ?_, rfl⟩
  have h3 := h2 _ hu
  rwa [show q + a - b - c = q - (b + c - a) by ring] at h3

/-- A differential that commutes with projections onto the steps of the filtration, as one that
is homogeneous for a grading does, has boundary depth zero. -/
theorem hasBoundaryDepth_zero_of_graded (π : ℤ → M →ₗ[R] M) (hπd : ∀ q, π q ∘ₗ d = d ∘ₗ π q)
    (hπ : ∀ q x, π q x ∈ F q) (hid : ∀ q, ∀ x ∈ F q, π q x = x) :
    HasBoundaryDepth d F 0 := by
  rintro q y ⟨hy, x, rfl⟩
  refine ⟨π q x, by rw [sub_zero]; exact hπ q x, ?_⟩
  rw [← LinearMap.comp_apply d, ← hπd q, LinearMap.comp_apply, hid q _ hy]

/-- Past the boundary depth the term `E_r^p` is the `p`-th graded piece of the homology, classes
of one cycle corresponding. -/
theorem nonempty_page_equiv_grHomology {b r : ℤ} (h : HasBoundaryDepth d F b) (hF : Antitone F)
    (hd : d ∘ₗ d = 0) (hr : b < r) (p : ℤ) :
    Nonempty (page d d F F F r p ≃ₗ[R] grHomology d d F p) := by
  have hdd : ∀ x, d (d x) = 0 := fun x => LinearMap.congr_fun hd x
  have hle : F p ⊓ LinearMap.ker d ≤ cycles d F F r p := fun z hz =>
    mem_cycles.mpr ⟨hz.1, by rw [LinearMap.mem_ker.1 hz.2]; exact zero_mem _⟩
  let φ : ↥(F p ⊓ LinearMap.ker d) →ₗ[R] page d d F F F r p :=
    (Submodule.mkQ _).comp (Submodule.inclusion hle)
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨hz, hdz⟩ := mem_cycles.mp z.2
    obtain ⟨u, hu, huz⟩ := h (p + r) ⟨hdz, LinearMap.mem_range_self d _⟩
    refine ⟨⟨z - u, sub_mem hz (hF (by omega) hu), ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, huz, sub_self]
    refine page_mk_eq_mk.mpr ?_
    change (z : M) - u - (z : M) ∈ _
    rw [sub_sub_cancel_left]
    refine neg_mem (Submodule.mem_sup_left (mem_cycles.mpr ⟨hF (by omega) hu, ?_⟩))
    rw [huz]
    exact hF (by omega) hdz
  have hker : LinearMap.ker φ =
      ((F (p + 1) ⊓ LinearMap.ker d) ⊔ (F p ⊓ LinearMap.range d)).submoduleOf
        (F p ⊓ LinearMap.ker d) := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker]
    refine (page_mk_eq_zero (z := Submodule.inclusion hle ⟨z, hz⟩)).trans ?_
    change z ∈ boundaries d d F F F r p ↔
      z ∈ (F (p + 1) ⊓ LinearMap.ker d) ⊔ (F p ⊓ LinearMap.range d)
    constructor
    · intro hz'
      obtain ⟨w, v, hw, -, -, hdv, rfl⟩ := mem_boundaries.mp hz'
      refine add_mem (Submodule.mem_sup_left ⟨hw, ?_⟩)
        (Submodule.mem_sup_right ⟨hdv, LinearMap.mem_range_self d v⟩)
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simpa [hdd] using LinearMap.mem_ker.1 hz.2
    · intro hz'
      obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.1 hz'
      refine add_mem (Submodule.mem_sup_left (mem_cycles.mpr ⟨hw.1, ?_⟩)) ?_
      · rw [LinearMap.mem_ker.1 hw.2]
        exact zero_mem _
      obtain ⟨u, hu, rfl⟩ := h p hv
      refine Submodule.mem_sup_right ⟨u, mem_cycles.mpr ⟨hF (by omega) hu, ?_⟩, rfl⟩
      exact hF (by omega) hv.1
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (φ.quotKerEquivOfSurjective hsurj)).symm⟩

end FilteredComplex
