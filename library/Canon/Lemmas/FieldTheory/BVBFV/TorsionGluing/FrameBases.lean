/-
Frames given by families of homogeneous vectors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Frames

/-!
# Frames of families of homogeneous vectors

A family `e` of homogeneous vectors gives in degree `k` the members `degreeFamily e k` of that
degree, and with them a frame.  Changing the basis of the cohomology changes a frame by the same
Berezinian (`BVBFV.abs_berezinian_frame_change`).

## Main definitions

* `BVBFV.degreeFamily vec k`: the members of degree `k` of a family.

## Main results

* `BVBFV.range_eq_range_frameFamily`
* `BVBFV.eq_zero_of_det_ne_zero`
* `BVBFV.card_degree_eq`
* `BVBFV.abs_berezinian_frame_change`
-/

open Module

noncomputable section

namespace BVBFV

/-- The members of degree `k` of a family of homogeneous vectors. -/
def degreeFamily {V : ℤ → Type*} {ι : Type*} {deg : ι → ℤ} (vec : ∀ x, V (deg x)) (k : ℤ) :
    {x // deg x = k} → V k :=
  fun x => x.2 ▸ vec x.1

theorem degreeFamily_sigma {V : ℤ → Type*} {ι : Type*} {deg : ι → ℤ} (vec : ∀ x, V (deg x))
    {k : ℤ} (x : {x // deg x = k}) :
    (⟨k, degreeFamily vec k x⟩ : Σ g, V g) = ⟨deg x.1, vec x.1⟩ := by
  obtain ⟨x, rfl⟩ := x
  rfl

variable {V : ℤ → Type*} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type*} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {D : ∀ g k, V g →ₗ[ℝ] V k}

/-- A basis made of `Φ u`, a family `e` and `D e` has the members of the frame of `e`. -/
theorem range_eq_range_frameFamily {u : GradedBasis V₀} {m : ℕ} {e : Fin m → Σ g, V g}
    {w : GradedBasis V}
    (hw : ∀ k x, x ∈ Set.range (w k) ↔ (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨
      ∃ r, (⟨(e r).1 - 1, D (e r).1 ((e r).1 - 1) (e r).2⟩ : Σ g, V g) = ⟨k, x⟩) (k : ℤ) :
    Set.range (w k) = Set.range (frameFamily Φ D u (degreeFamily fun r => (e r).2) k) := by
  have target : ∀ (g l : ℤ) (v : V g), l = g - 1 →
      (⟨g - 1, D g (g - 1) v⟩ : Σ g, V g) = ⟨l, D g l v⟩ := by
    rintro g l v rfl
    rfl
  have hD : ∀ (g : ℤ) (z : Σ g, V g) (v : V g) (l : ℤ), z = ⟨g, v⟩ → l = g - 1 →
      (⟨z.1 - 1, D z.1 (z.1 - 1) z.2⟩ : Σ g, V g) = ⟨l, D g l v⟩ := by
    rintro g z v l rfl hl
    exact target g l v hl
  ext x
  rw [hw]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩)
    · exact ⟨.inl i, rfl⟩
    · have hk : (e r).1 = k := congrArg Sigma.fst hr
      exact ⟨.inr (.inl ⟨r, hk⟩), eq_of_heq (Sigma.mk.inj
        ((degreeFamily_sigma (fun r => (e r).2) ⟨r, hk⟩).trans hr)).2⟩
    · have hk : (e r).1 - 1 = k := congrArg Sigma.fst hr
      exact ⟨.inr (.inr ⟨r, by omega⟩), eq_of_heq (Sigma.mk.inj
        ((hD (k + 1) (e r) _ k (degreeFamily_sigma (fun r => (e r).2) ⟨r, by omega⟩).symm
          (by ring)).symm.trans hr)).2⟩
  · rintro ⟨i | r | r, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr (.inl ⟨r.1, (degreeFamily_sigma (fun r => (e r).2) r).symm⟩)
    · exact .inr (.inr ⟨r.1, hD (k + 1) (e r.1) _ k
        (degreeFamily_sigma (fun r => (e r).2) r).symm (by ring)⟩)

/-- A family whose boundaries pair with it by an invertible matrix is independent modulo
cycles. -/
theorem eq_zero_of_det_ne_zero {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {m : ℕ}
    {e : Fin m → Σ g, V g}
    (hdet : (Matrix.of fun r s => b ((e r).1 - 1) (e s).1 (D (e r).1 ((e r).1 - 1) (e r).2)
      (e s).2).det ≠ 0)
    (g : ℤ) (c : {r // (e r).1 = g} → ℝ)
    (hc : D g (g - 1) (∑ x, c x • degreeFamily (fun r => (e r).2) g x) = 0) : c = 0 := by
  let c' : Fin m → ℝ := fun r => if h : (e r).1 = g then c ⟨r, h⟩ else 0
  have hc' : c' = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun s => ?_)
    have h := congrArg (fun v => b (g - 1) (e s).1 v (e s).2) hc
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, smul_eq_mul] at h
    rw [Pi.zero_apply, ← h]
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun r => (e r).1 = g) (Finset.subset_univ _)
        fun r _ hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [c', hr],
      Finset.sum_subtype _ (p := fun r => (e r).1 = g) fun r => by simp]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨x, rfl⟩ := x
    simp [c', degreeFamily]
  funext x
  simpa [c', x.2] using congrFun hc' x.1

variable (hker : ∀ g, LinearMap.ker (D g (g - 1)) =
    LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g))
  (hdisj : ∀ g, Disjoint (LinearMap.range (Φ g)) (LinearMap.range (D (g + 1) g)))
  (hΦ : ∀ g, Function.Injective (Φ g))
  {ι : ℤ → Type*} [∀ k, Fintype (ι k)] {E : ∀ k, ι k → V k}
  (hind : ∀ k, ∀ c : ι k → ℝ, D k (k - 1) (∑ r, c r • E k r) = 0 → c = 0)
  (hspan : ∀ k, ⊤ ≤ LinearMap.ker (D k (k - 1)) ⊔ Submodule.span ℝ (Set.range (E k)))

include hker hdisj hΦ hind hspan in
/-- Changing the basis of the cohomology changes the frame by the same Berezinian. -/
theorem abs_berezinian_frame_change (hfin : {g | Nontrivial (V g)}.Finite) {u u' : GradedBasis V₀}
    {w w' : GradedBasis V}
    (hw : ∀ k, Set.range (w k) = Set.range (frameFamily Φ D u E k))
    (hw' : ∀ k, Set.range (w' k) = Set.range (frameFamily Φ D u' E k)) :
    |berezinian w w'| = |berezinian u u'| := by
  classical
  choose F hF using exists_frame_basis hker hdisj hΦ u hind hspan
  choose F' hF' using exists_frame_basis hker hdisj hΦ u' hind hspan
  have key : ∀ k, |(w k).det (w' k)| = |(u k).det (u' k)| := by
    intro k
    let σ : Fin (finrank ℝ (V₀ k)) ⊕ ι k ⊕ ι (k + 1) ≃ Fin (finrank ℝ (V k)) :=
      (F k).indexEquiv (w k)
    rw [abs_det_eq_of_range_subset (F' k) (w' k) (by rw [hF', hw']) σ,
      ← (w k).det_mul_det ((F k).reindex σ), abs_mul,
      abs_det_eq_of_mem_range (w k) ((F k).reindex σ) LinearMap.id Function.injective_id
        (fun i => by
          rw [LinearMap.id_apply, Basis.range_reindex, hF, ← hw]
          exact ⟨i, rfl⟩),
      LinearMap.det_id, abs_one, one_mul,
      show ((F k).reindex σ).det ((F' k).reindex σ) = (F k).det (F' k) by
        rw [Basis.det_reindex]; congr 1; funext i; simp]
    have hmat : (F k).toMatrix (F' k) = Matrix.fromBlocks ((u k).toMatrix (u' k)) 0 0 1 := by
      ext i j
      rcases j with j | j
      · have hΦu : F' k (.inl j) = ∑ l, (u k).repr (u' k j) l • F k (.inl l) := by
          rw [hF, hF']
          simp only [frameFamily, Sum.elim_inl, ← map_smul, ← map_sum, (u k).sum_repr]
        rw [Basis.toMatrix_apply, hΦu, map_sum]
        rcases i with i | i <;> simp [Finsupp.single_apply, Basis.toMatrix_apply]
      · rw [Basis.toMatrix_apply, show F' k (.inr j) = F k (.inr j) by rw [hF, hF']; rfl,
          Basis.repr_self]
        rcases i with i | i <;> simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [Basis.det_apply, Basis.det_apply, hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one]
  have hfin₀ : ∀ g, Nontrivial (V₀ g) → g ∈ hfin.toFinset := fun g hg => by
    rw [hfin.mem_toFinset]
    exact (hΦ g).nontrivial
  rw [berezinian_eq_prod w w' (s := hfin.toFinset) fun g hg => hfin.mem_toFinset.2 hg,
    berezinian_eq_prod u u' (s := hfin.toFinset) hfin₀, Finset.abs_prod, Finset.abs_prod]
  exact Finset.prod_congr rfl fun k _ => by rw [abs_zpow, abs_zpow, key]

include hind hspan in
/-- Two completions of the cycles have equally many members in each degree. -/
theorem card_degree_eq {ι' : ℤ → Type*} [∀ k, Fintype (ι' k)] {E' : ∀ k, ι' k → V k}
    (hind' : ∀ k, ∀ c : ι' k → ℝ, D k (k - 1) (∑ r, c r • E' k r) = 0 → c = 0)
    (hspan' : ∀ k, ⊤ ≤ LinearMap.ker (D k (k - 1)) ⊔ Submodule.span ℝ (Set.range (E' k)))
    (k : ℤ) : Fintype.card (ι k) = Fintype.card (ι' k) :=
  (card_frame hind hspan k).trans (card_frame hind' hspan' k).symm

/-- The number of members of a family with a property of their degrees depends only on the numbers
of members in the degrees. -/
theorem card_subtype_eq_of_degree {α β : Type*} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ)
    (h : ∀ k, Fintype.card {x // f x = k} = Fintype.card {y // g y = k}) (p : ℤ → Prop)
    [Fintype {x // p (f x)}] [Fintype {y // p (g y)}] :
    Fintype.card {x // p (f x)} = Fintype.card {y // p (g y)} := by
  let σ : α ≃ β := Equiv.ofFiberEquiv fun k => Fintype.equivOfCardEq (h k)
  exact Fintype.card_congr (σ.subtypeEquiv fun x => by
    rw [Equiv.ofFiberEquiv_map (fun k => Fintype.equivOfCardEq (h k)) x])

end BVBFV
