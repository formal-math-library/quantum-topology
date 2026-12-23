/-
Maps of filtered free modules whose leading part is a bijection of generators.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Order.WellFounded

/-!
# The energy filtration lemma

Let `G'` be a set of generators with a weight `w` in a preorder, and let `f` be a linear map
between free modules that sends a generator `x` to `e x`, for a bijection `e` onto `G'`, plus
generators of weight less than that of `e x`.

* `bijective_of_upperTriangular`: if the strict order that `w` induces on `G'` is well-founded,
  as for finitely many generators or a filtration bounded below, then `f` is bijective.
* `bijective_of_upperTriangular_of_finite`, `bijective_of_upperTriangular_of_boundedBelow`:
  these two cases.

This is the lemma of Ozsváth and Szabó on filtered maps with an isomorphism as leading part.
-/

namespace FloerAnalysis.EnergyFiltration

variable {k G G' P : Type*} [Ring k] [Preorder P] {w : G' → P}

/-- A map that sends every generator `x` to `x` plus generators of smaller weight is injective. -/
theorem injective_of_unitriangular (f : (G' →₀ k) →ₗ[k] (G' →₀ k))
    (hf : ∀ x, f (Finsupp.single x 1) - Finsupp.single x 1 ∈
      Finsupp.supported k k {y | w y < w x}) :
    Function.Injective f := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  obtain ⟨y, hy, hmax⟩ := v.support.exists_maximalFor w (Finsupp.support_nonempty_iff.2 hne)
  have hsum : f v = ∑ x ∈ v.support, v x • f (Finsupp.single x 1) := by
    conv_lhs => rw [← v.sum_single]
    simp only [Finsupp.sum, map_sum, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hterm : ∀ x ∈ v.support, f (Finsupp.single x 1) y = Finsupp.single x (1 : k) y := by
    intro x hx
    have hnot : ¬ w y < w x := fun hlt => hlt.not_ge (hmax hx hlt.le)
    have h0 := (Finsupp.mem_supported' k _).1 (hf x) y hnot
    exact sub_eq_zero.1 h0
  have h1 : f v y = v y := by
    rw [hsum, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
    · simp [hterm y hy]
    · intro x hx hxy
      simp [hterm x hx, Finsupp.single_eq_of_ne (Ne.symm hxy)]
    · exact fun h => (h hy).elim
  exact Finsupp.mem_support_iff.1 hy (by rw [← h1, hv, Finsupp.zero_apply])

/-- A map that sends every generator `x` to `x` plus generators of smaller weight, for a
well-founded strict order on the generators, is surjective. -/
theorem surjective_of_unitriangular (hwf : WellFounded fun x y : G' => w x < w y)
    (f : (G' →₀ k) →ₗ[k] (G' →₀ k))
    (hf : ∀ x, f (Finsupp.single x 1) - Finsupp.single x 1 ∈
      Finsupp.supported k k {y | w y < w x}) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← Finsupp.supported_univ,
    Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨x, -, rfl⟩
  induction x using hwf.induction with
  | _ x ih =>
    have hle : Finsupp.supported k k {y | w y < w x} ≤ LinearMap.range f := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact ih y hy
    simpa using sub_mem (LinearMap.mem_range_self f (Finsupp.single x 1)) (hle (hf x))

/-- **The energy filtration lemma.**  A linear map of free modules that sends each generator `x`
to `e x`, for a bijection `e` of the generators, plus generators of weight less than that of
`e x`, is bijective when the weights induce a well-founded strict order. -/
theorem bijective_of_upperTriangular (hwf : WellFounded fun x y : G' => w x < w y) (e : G ≃ G')
    (f : (G →₀ k) →ₗ[k] (G' →₀ k))
    (hf : ∀ x, f (Finsupp.single x 1) - Finsupp.single (e x) 1 ∈
      Finsupp.supported k k {y | w y < w (e x)}) :
    Function.Bijective f := by
  let L : (G →₀ k) ≃ₗ[k] (G' →₀ k) := Finsupp.domLCongr e
  have hg : ∀ x, (f.comp L.symm.toLinearMap) (Finsupp.single x 1) - Finsupp.single x 1 ∈
      Finsupp.supported k k {y | w y < w x} := by
    intro x
    simpa [L, Finsupp.domLCongr] using hf (e.symm x)
  have h : Function.Bijective (f.comp L.symm.toLinearMap) :=
    ⟨injective_of_unitriangular _ hg, surjective_of_unitriangular hwf _ hg⟩
  have hfun : ⇑f = ⇑(f.comp L.symm.toLinearMap) ∘ ⇑L := by
    funext v
    simp
  rw [hfun]
  exact h.comp L.bijective

/-- The energy filtration lemma for finitely many generators. -/
theorem bijective_of_upperTriangular_of_finite [Finite G'] (w : G' → P) (e : G ≃ G')
    (f : (G →₀ k) →ₗ[k] (G' →₀ k))
    (hf : ∀ x, f (Finsupp.single x 1) - Finsupp.single (e x) 1 ∈
      Finsupp.supported k k {y | w y < w (e x)}) :
    Function.Bijective f :=
  haveI : Std.Irrefl fun x y : G' => w x < w y := ⟨fun x => lt_irrefl (w x)⟩
  haveI : IsTrans G' fun x y => w x < w y := ⟨fun _ _ _ => lt_trans⟩
  bijective_of_upperTriangular (Finite.wellFounded_of_trans_of_irrefl _) e f hf

/-- The energy filtration lemma for a filtration that is bounded below: for every bound only
finitely many generators have weight below it. -/
theorem bijective_of_upperTriangular_of_boundedBelow (w : G' → P)
    (hbb : ∀ r : P, {y | w y ≤ r}.Finite) (e : G ≃ G') (f : (G →₀ k) →ₗ[k] (G' →₀ k))
    (hf : ∀ x, f (Finsupp.single x 1) - Finsupp.single (e x) 1 ∈
      Finsupp.supported k k {y | w y < w (e x)}) :
    Function.Bijective f := by
  refine bijective_of_upperTriangular (Subrelation.wf ?_ (InvImage.wf
    (fun y : G' => (hbb (w y)).toFinset.card) Nat.lt_wfRel.wf)) e f hf
  intro x y hxy
  refine Finset.card_lt_card ?_
  rw [Set.Finite.toFinset_ssubset_toFinset]
  exact ⟨fun z hz => le_trans hz hxy.le, fun hsub => hxy.not_ge (hsub (le_refl (w y)))⟩

end FloerAnalysis.EnergyFiltration
