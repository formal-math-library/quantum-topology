/-
Filtered homotopy equivalences of filtered differential modules.
-/
import Canon.Lemmas.Filtration.Cancellation
import Canon.Lemmas.Filtration.Collapse
import Canon.Lemmas.Homology.GradedCancellation
import Canon.Lemmas.Homology.PageComparison

/-!
# Filtered homotopy equivalences

Two filtered differential modules are filtered homotopy equivalent when there are chain maps in
the two directions whose composites are homotopic to the identities, the maps and the homotopies
respecting the filtrations.  This is stronger than having the same filtered homology: such an
equivalence keeps every page of the spectral sequence from the first one on, together with its
differential, and the boundary depth.

## Main definition and results

* `FilteredComplex.FilteredHomotopyEquiv`: the relation, which is an equivalence relation.
* `FilteredComplex.filteredHomotopyEquiv_reindex`: renaming and rescaling generators.
* `FilteredComplex.filteredHomotopyEquiv_redMatrix`,
  `FilteredComplex.filteredHomotopyEquiv_matching`: cancellation of generators.
* `FilteredComplex.FilteredHomotopyEquiv.exists_pageEquiv`: the pages with their differentials.
* `FilteredComplex.FilteredHomotopyEquiv.hasBoundaryDepth_iff`: the boundary depth.
-/

namespace FilteredComplex

section Basic

variable {R M M' M'' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The filtered differential modules `(M, d, F)` and `(M', d', F')` are filtered homotopy
equivalent: there are chain maps in the two directions and homotopies from their composites to
the identities, all four of them respecting the filtrations. -/
def FilteredHomotopyEquiv (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (d' : M' →ₗ[R] M')
    (F' : ℤ → Submodule R M') : Prop :=
  ∃ (f : M →ₗ[R] M') (g : M' →ₗ[R] M) (k : M →ₗ[R] M) (k' : M' →ₗ[R] M'),
    f ∘ₗ d = d' ∘ₗ f ∧ g ∘ₗ d' = d ∘ₗ g ∧ g ∘ₗ f = LinearMap.id - d ∘ₗ k - k ∘ₗ d ∧
      f ∘ₗ g = LinearMap.id - d' ∘ₗ k' - k' ∘ₗ d' ∧ (∀ n, ∀ x ∈ F n, f x ∈ F' n) ∧
      (∀ n, ∀ x ∈ F' n, g x ∈ F n) ∧ (∀ n, ∀ x ∈ F n, k x ∈ F n) ∧
      ∀ n, ∀ x ∈ F' n, k' x ∈ F' n

variable {d : M →ₗ[R] M} {F : ℤ → Submodule R M} {d' : M' →ₗ[R] M'} {F' : ℤ → Submodule R M'}
  {d'' : M'' →ₗ[R] M''} {F'' : ℤ → Submodule R M''}

/-- Filtered homotopy equivalence is reflexive. -/
theorem FilteredHomotopyEquiv.refl (d : M →ₗ[R] M) (F : ℤ → Submodule R M) :
    FilteredHomotopyEquiv d F d F :=
  ⟨LinearMap.id, LinearMap.id, 0, 0, rfl, rfl, by simp, by simp, fun _ _ h => h, fun _ _ h => h,
    fun _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- Filtered homotopy equivalence is symmetric. -/
theorem FilteredHomotopyEquiv.symm (h : FilteredHomotopyEquiv d F d' F') :
    FilteredHomotopyEquiv d' F' d F := by
  obtain ⟨f, g, k, k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨g, f, k', k, h2, h1, h4, h3, h6, h5, h8, h7⟩

/-- The composite of two homotopy inverses is homotopic to the identity. -/
private theorem comp_homotopy (f : M →ₗ[R] M') (g : M' →ₗ[R] M) (f₁ : M' →ₗ[R] M'')
    (g₁ : M'' →ₗ[R] M') (k : M →ₗ[R] M) (k₁ : M' →ₗ[R] M') (hf : f ∘ₗ d = d' ∘ₗ f)
    (hg : g ∘ₗ d' = d ∘ₗ g) (hgf : g ∘ₗ f = LinearMap.id - d ∘ₗ k - k ∘ₗ d)
    (hgf₁ : g₁ ∘ₗ f₁ = LinearMap.id - d' ∘ₗ k₁ - k₁ ∘ₗ d') :
    (g ∘ₗ g₁) ∘ₗ (f₁ ∘ₗ f) =
      LinearMap.id - d ∘ₗ (k + g ∘ₗ k₁ ∘ₗ f) - (k + g ∘ₗ k₁ ∘ₗ f) ∘ₗ d := by
  refine LinearMap.ext fun x => ?_
  have e1 := LinearMap.congr_fun hgf x
  have e2 := LinearMap.congr_fun hgf₁ (f x)
  have e3 := LinearMap.congr_fun hf x
  have e4 := LinearMap.congr_fun hg (k₁ (f x))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at e1 e2 e3 e4
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    map_add, e2, map_sub, e1, e4, e3]
  abel

/-- Filtered homotopy equivalence is transitive. -/
theorem FilteredHomotopyEquiv.trans (h : FilteredHomotopyEquiv d F d' F')
    (h' : FilteredHomotopyEquiv d' F' d'' F'') : FilteredHomotopyEquiv d F d'' F'' := by
  obtain ⟨f, g, k, k', a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨f₁, g₁, k₁, k₁', b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  refine ⟨f₁ ∘ₗ f, g ∘ₗ g₁, k + g ∘ₗ k₁ ∘ₗ f, k₁' + f₁ ∘ₗ k' ∘ₗ g₁, ?_, ?_,
    comp_homotopy f g f₁ g₁ k k₁ a1 a2 a3 b3, comp_homotopy g₁ f₁ g f k₁' k' b2 b1 b4 a4,
    fun n x hx => b5 n _ (a5 n x hx), fun n x hx => a6 n _ (b6 n x hx),
    fun n x hx => add_mem (a7 n x hx) (a6 n _ (b7 n _ (a5 n x hx))),
    fun n x hx => add_mem (b8 n x hx) (b5 n _ (a8 n _ (b6 n x hx)))⟩
  · rw [LinearMap.comp_assoc, a1, ← LinearMap.comp_assoc, b1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, b2, ← LinearMap.comp_assoc, a2, LinearMap.comp_assoc]

/-- A linear equivalence that commutes with the differentials and carries each term of one
filtration onto the corresponding term of the other is a filtered homotopy equivalence. -/
theorem filteredHomotopyEquiv_of_linearEquiv (e : M ≃ₗ[R] M') (he : ∀ x, e (d x) = d' (e x))
    (hF : ∀ n x, x ∈ F n ↔ e x ∈ F' n) : FilteredHomotopyEquiv d F d' F' := by
  refine ⟨e.toLinearMap, e.symm.toLinearMap, 0, 0, LinearMap.ext fun x => he x,
    LinearMap.ext fun x => e.injective ?_, ?_, ?_, fun n x hx => (hF n x).1 hx,
    fun n x hx => (hF n _).2 ?_, fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  · simp [he]
  · ext x; simp
  · ext x; simp
  · simpa using hx

/-- Filtered homotopy equivalence only sees the terms of the filtrations at the values of a map
of indices: the filtrations may be reindexed by any map. -/
theorem FilteredHomotopyEquiv.comap (h : FilteredHomotopyEquiv d F d' F') (φ : ℤ → ℤ) :
    FilteredHomotopyEquiv d (fun n => F (φ n)) d' (fun n => F' (φ n)) := by
  obtain ⟨f, g, k, k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨f, g, k, k', h1, h2, h3, h4, fun n => h5 _, fun n => h6 _, fun n => h7 _, fun n => h8 _⟩

/-- Filtered homotopy equivalent modules have the same filtered homology. -/
theorem FilteredHomotopyEquiv.filteredEquiv (h : FilteredHomotopyEquiv d F d' F') :
    FilteredEquiv d F d' F' := by
  obtain ⟨f, g, k, k', h1, h2, h3, h4, h5, h6, -, -⟩ := h
  exact filteredEquiv_of_homotopy f g h1 h2 k k' h3 h4 h5 h6

/-- Filtered homotopy equivalent modules have isomorphic homology. -/
theorem FilteredHomotopyEquiv.nonempty_homologyEquiv (h : FilteredHomotopyEquiv d F d' F') :
    Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d'))) :=
  ⟨h.filteredEquiv.choose⟩

/-- Filtered homotopy equivalent modules have the same bounds for the boundary depth. -/
theorem FilteredHomotopyEquiv.hasBoundaryDepth_iff (h : FilteredHomotopyEquiv d F d' F')
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hF : Antitone F) (hF' : Antitone F') {b : ℤ}
    (hb : 0 ≤ b) : HasBoundaryDepth d F b ↔ HasBoundaryDepth d' F' b := by
  obtain ⟨f, g, k, k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨fun hD => hD.of_homotopy hb hd' hF' g f k' h2 h1 h4 h6 h5 h8,
    fun hD => hD.of_homotopy hb hd hF f g k h1 h2 h3 h5 h6 h7⟩

end Basic

section Page

universe u v w

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] {M' : Type w}
  [AddCommGroup M'] [Module R M'] {d : M →ₗ[R] M} {F : ℤ → Submodule R M} {d' : M' →ₗ[R] M'}
  {F' : ℤ → Submodule R M'}

/-- **The pages of filtered homotopy equivalent modules.**  From the first page on, the spectral
sequences of filtered homotopy equivalent differential modules are isomorphic: for every `r ≥ 1`
there are linear equivalences of the terms `E_r^p` that commute with the differentials `d_r`. -/
theorem FilteredHomotopyEquiv.exists_pageEquiv (h : FilteredHomotopyEquiv d F d' F')
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hF : Antitone F) (hF' : Antitone F') {r : ℤ}
    (hr : 1 ≤ r) :
    ∃ φ : ∀ p : ℤ, page d d F F F r p ≃ₗ[R] page d' d' F' F' F' r p,
      ∀ (p : ℤ) (x : page d d F F F r p),
        φ (p + r) (pageDifferential d d d F F F F hd hd r p x) =
          pageDifferential d' d' d' F' F' F' F' hd' hd' r p (φ p x) := by
  obtain ⟨f, g, k, k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hbij : ∀ p, Function.Bijective (pageMap d d d' d' F F F F' F' F' f f f h1 h1
      (fun q x hx => h5 q x hx) (fun q x hx => h5 q x hx) (fun q x hx => h5 q x hx) r p) := by
    intro p
    refine pageMap_bijective_of_homotopy d d F F F d' d' F' F' F' f f f g g g (-k) (-k) (-k')
      (-k') hd hd' h1 h1 h2 h2 ?_ ?_ hF hF hF' hF' _ _ _ (fun q x hx => h6 q x hx)
      (fun q x hx => h6 q x hx) (fun q x hx => h6 q x hx)
      (fun q x hx => neg_mem (h7 q x hx)) (fun q x hx => neg_mem (h7 q x hx))
      (fun q x hx => neg_mem (h8 q x hx)) (fun q x hx => neg_mem (h8 q x hx)) hr p
    · rw [h3, LinearMap.comp_neg, LinearMap.neg_comp]
      abel
    · rw [h4, LinearMap.comp_neg, LinearMap.neg_comp]
      abel
  refine ⟨fun p => LinearEquiv.ofBijective _ (hbij p), fun p x => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk _ : page d' d' F' F' F' r (p + r)) = Submodule.Quotient.mk _
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact LinearMap.congr_fun h1 z.1

end Page

section Matrix

open Matrix

variable {R : Type*} [Ring R] {G G' : Type*} [Fintype G] [Fintype G']

/-- Renaming the generators of a based differential module by a bijection `β` and rescaling
them by units `u` is a filtered homotopy equivalence: if `u x * A (β x) (β y) = B x y * u y` for
all generators `x`, `y`, the differentials `x ↦ x ᵥ* A` and `x ↦ x ᵥ* B` are filtered homotopy
equivalent for the degree `q` and its pullback along `β`. -/
theorem filteredHomotopyEquiv_reindex (A : Matrix G G R) (B : Matrix G' G' R) (β : G' ≃ G)
    (u : G' → Rˣ) (h : ∀ x y, (u x : R) * A (β x) (β y) = B x y * (u y : R)) (q : G → ℤ) :
    FilteredHomotopyEquiv A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q) B.vecMulLinear
      (degreeFiltration (Pi.basisFun R G') fun x => q (β x)) := by
  have h' : ∀ x y, A (β x) (β y) * ((u y)⁻¹ : Rˣ) = ((u x)⁻¹ : Rˣ) * B x y := fun x y => by
    calc A (β x) (β y) * ((u y)⁻¹ : Rˣ)
        = ((u x)⁻¹ : Rˣ) * ((u x : R) * A (β x) (β y)) * ((u y)⁻¹ : Rˣ) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u x)⁻¹ : Rˣ) * B x y := by
          rw [h x y, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  refine filteredHomotopyEquiv_of_linearEquiv (Cancellation.scaleEquiv β fun y => (u y)⁻¹)
    (fun x => ?_) (fun n x => ?_)
  · funext y
    simp only [Cancellation.scaleEquiv_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    rw [Finset.sum_mul, ← Equiv.sum_comp β]
    exact Finset.sum_congr rfl fun x' _ => by rw [mul_assoc, h', mul_assoc]
  · rw [mem_degreeFiltration_basisFun_iff, mem_degreeFiltration_basisFun_iff,
      ← Equiv.forall_congr_right β]
    refine forall_congr' fun y => imp_congr ?_ Iff.rfl
    rw [Cancellation.scaleEquiv_apply]
    exact not_congr (Units.mul_left_eq_zero _).symm

variable {ιU ιV ιW : Type*} [Fintype ιU] [Fintype ιV] [Fintype ιW] [DecidableEq ιU]
  [DecidableEq ιV]

/-- **Cancellation is a filtered homotopy equivalence.**  Let `A * A = 0` on generators divided
into three families `U`, `V`, `W`, let the block of `A` from `U` to `V` have an inverse `ψ`, and
let neither `A` nor `ψ` lower the degree `q`.  Then the differentials of `A` and of the reduced
matrix on `W` are filtered homotopy equivalent for the degree filtrations. -/
theorem filteredHomotopyEquiv_redMatrix (A : Matrix G G R) (hA : A * A = 0)
    (e : ιU ⊕ ιV ⊕ ιW ≃ G) (ψ : Matrix ιV ιU R)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1)
    (q : G → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hψ : ∀ v u, ψ v u ≠ 0 → q (e (Sum.inr (Sum.inl v))) ≤ q (e (Sum.inl u))) :
    FilteredHomotopyEquiv A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q)
      (Cancellation.redMatrix A e ψ).vecMulLinear
      (degreeFiltration (Pi.basisFun R ιW) fun w => q (e (Sum.inr (Sum.inr w)))) := by
  refine ⟨Cancellation.matrixProj A e ψ, Cancellation.matrixIncl A e ψ,
    Cancellation.matrixHtpy e ψ, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => by simp⟩
  · exact LinearMap.ext fun x => Cancellation.matrixProj_vecMul A e ψ hA h₁ h₂ x
  · exact LinearMap.ext fun y => Cancellation.matrixIncl_vecMul A e ψ hA h₁ h₂ y
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [Cancellation.matrixIncl_matrixProj A e ψ hA h₁ h₂ x, sub_sub]
  · refine LinearMap.ext fun y => ?_
    simpa using Cancellation.matrixProj_matrixIncl A e ψ y
  · intro n x hx
    rw [mem_degreeFiltration_basisFun_iff] at hx ⊢
    intro w hw
    rw [Cancellation.matrixProj_apply] at hw
    by_cases hxw : x (e (Sum.inr (Sum.inr w))) = 0
    · rw [hxw, zero_sub, neg_ne_zero] at hw
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hu)
      exact (hx _ (left_ne_zero_of_mul hv)).trans
        ((hψ v u (right_ne_zero_of_mul hv)).trans (hq _ _ (right_ne_zero_of_mul hu)))
    · exact hx _ hxw
  · intro n y hy
    rw [mem_degreeFiltration_basisFun_iff] at hy ⊢
    intro g hg
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with u | v | w
    · rw [Cancellation.matrixIncl_apply_inl, neg_ne_zero] at hg
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hv)
      exact (hy w (left_ne_zero_of_mul hw)).trans
        ((hq _ _ (right_ne_zero_of_mul hw)).trans (hψ v u (right_ne_zero_of_mul hv)))
    · exact absurd (Cancellation.matrixIncl_apply_inr_inl A e ψ y v) hg
    · rw [Cancellation.matrixIncl_apply_inr_inr] at hg
      exact hy w hg
  · intro n x hx
    rw [mem_degreeFiltration_basisFun_iff] at hx ⊢
    intro g hg
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with u | t
    · rw [Cancellation.matrixHtpy_apply_inl] at hg
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      exact (hx _ (left_ne_zero_of_mul hv)).trans (hψ v u (right_ne_zero_of_mul hv))
    · exact absurd (Cancellation.matrixHtpy_apply_inr e ψ x t) hg

omit [Fintype ιU] [Fintype ιV] [DecidableEq ιU] [DecidableEq ιV] in
/-- **Cancellation along a matching is a filtered homotopy equivalence.**  If the block of `A`
from `e (inl k)` to `e (inr (inl k'))` is diagonal with unit entries `ε`, if `A` does not lower
the degree `q` and matched generators have equal degrees, and `B` is the matrix left on the
unmatched generators, the differentials of `A` and `B` are filtered homotopy equivalent. -/
theorem filteredHomotopyEquiv_matching {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix G G R) (hA : A * A = 0) (e : K ⊕ K ⊕ ιW ≃ G) (ε : K → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then (ε k : R) else 0)
    (B : Matrix ιW ιW R)
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (q : G → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hK : ∀ k, q (e (Sum.inl k)) = q (e (Sum.inr (Sum.inl k)))) :
    FilteredHomotopyEquiv A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q) B.vecMulLinear
      (degreeFiltration (Pi.basisFun R ιW) fun w => q (e (Sum.inr (Sum.inr w)))) := by
  rw [← Cancellation.redMatrix_diagonal A e ε B hB]
  refine filteredHomotopyEquiv_redMatrix A hA e _ (Cancellation.matching_mul_diagonal A e ε hε)
    (Cancellation.matching_diagonal_mul A e ε hε) q hq fun v u hvu => ?_
  obtain rfl : v = u := by
    by_contra h
    exact hvu (Matrix.diagonal_apply_ne _ h)
  exact (hK v).ge

end Matrix

end FilteredComplex
