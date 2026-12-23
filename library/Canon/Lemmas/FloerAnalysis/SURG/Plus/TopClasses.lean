/-
The classes of triangles of index zero at two tops and their labelled sum.
-/
import Canon.Lemmas.FloerAnalysis.HS.TopProduct
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LabelledMatrices

/-!
# The classes at two tops

Let classes of discs at the first top have all jumps across the middle family, except across one
circle, and let the height of a generator of the pair of the outer families measure the index of
the classes from the third top.  Then a class of index zero at the two tops with the jump of a
reference class across that circle and non-negative multiplicity at the basepoint ends at the third
top and misses the basepoint.  So the labelled sum of the triangles at a label that fixes this
jump is the third top, once the triangles there that vanish at some test points are odd in number.

## Main definitions

* `FloerAnalysis.Surgery.Plus.HasMiddleJumps`: periodic classes with all but one jump.

## Main results

* `FloerAnalysis.Surgery.Plus.multiplicity_eq_zero_of_jump`: the classes of index zero.
* `FloerAnalysis.Surgery.Plus.coeff_labelledTriangles_eq_single`: the labelled sum.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set
open FloerAnalysis.Degeneration (Gen exponentOf_eq)
open FloerAnalysis.Weighted

noncomputable section

namespace FloerAnalysis.Surgery.Plus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Classes of discs of index zero from `x` to itself, zero at `p`, take all jumps across the
circles of the second family that are zero across the circle `k₀`. -/
def HasMiddleJumps (a b : Fin d → Circle → S) (p : S) (k₀ : Fin d) (x : Gen a b) : Prop :=
  ∀ n : Fin d → ℤ, n k₀ = 0 → ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 x.1)
      (f : S → ℤ),
    IsDomain (range ∘ a) (range ∘ b) φ f ∧ IsMaslovIndex (range ∘ a) (range ∘ b) φ 0 ∧ f p = 0 ∧
      ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (n k)

variable {a b c : Fin d → Circle → S} {p : S} {k₀ : Fin d} {x : Gen a b} {y : Gen b c}
  {z₀ : Gen a c}

/-- **Classes of index zero with the jump of the reference class.** -/
theorem multiplicity_eq_zero_of_jump (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hba : Crosses b a) (hp₁ : ∀ k, p ∉ range (a k)) (hp₂ : ∀ k, p ∉ range (b k))
    (hp₃ : ∀ k, p ∉ range (c k)) (hx : HasMiddleJumps a b p k₀ x) {D : Gen a c → ℕ}
    (hD : ∀ z (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) z₀.1 z.1) μ n,
      IsMaslovIndex (range ∘ a) (range ∘ c) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) p φ n → μ = D z + 2 * n)
    (hD0 : ∀ z, D z = 0 → z = z₀)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 z₀.1}
    {f₀ : S → ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ 0)
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (h₀ : f₀ p = 0) {z : Gen a c}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 z.1}
    {f : S → ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0)
    (hf : HS.IsTriangleMultiplicities a b c ψ f) (hnn : 0 ≤ f p) {t₀ : ℝ} {j₀ : ℤ}
    (hta₀ : ∀ i, b k₀ (Circle.exp t₀) ∉ range (a i))
    (htc₀ : ∀ i, b k₀ (Circle.exp t₀) ∉ range (c i))
    (hj : HasJump f (b k₀) t₀ j₀) (hj₀ : HasJump f₀ (b k₀) t₀ j₀) :
    f p = 0 ∧ z = z₀ := by
  classical
  have htimes : ∀ k, ∃ t : ℝ, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ (k = k₀ → t = t₀) := fun k => by
    obtain ⟨t, hta, htc⟩ := HS.exists_angle_notMem_two ha hb hc hba hbc k
    by_cases hk : k = k₀
    · exact ⟨t₀, hk ▸ hta₀, hk ▸ htc₀, fun _ => rfl⟩
    · exact ⟨t, hta, htc, fun h => absurd h hk⟩
  choose t hta htc ht₀ using htimes
  choose i hi using fun k => HS.exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose i₀ hi₀ using fun k => HS.exists_hasJump_second ha hb hc hf₀ (hta k) (htc k)
  have hk₀ : i₀ k₀ - i k₀ = 0 := by
    have h₁ := hi k₀
    have h₂ := hi₀ k₀
    rw [ht₀ k₀ rfl] at h₁ h₂
    rw [h₁.unique hj, h₂.unique hj₀, sub_self]
  obtain ⟨π₀, g, hg, hμπ, hgp, hjπ⟩ := hx (fun k => i₀ k - i k) hk₀
  have hμ' := Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμπ hμ
  have hF : HS.IsTriangleMultiplicities a b c (spliceFirst π₀ ψ) (g + f) := fun q h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((hg q (by simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]; exact ⟨h₁, h₂⟩) _).2 rfl) (hf q h₁ h₂ h₃)
  obtain ⟨φ, hμφ, hφ⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
    y.2.1 y.2.2 z₀.2.1 z₀.2.2 z.2.1 z.2.2 hμ₀ hμ' hf₀ hF fun k =>
      ⟨t k, i₀ k, hta k, htc k, by
        have h := (hjπ k (t k) (hta k)).add (hi k)
        rwa [sub_add_cancel] at h, hi₀ k⟩
  have key := hD z φ _ _ hμφ (hφ p hp₁ hp₂ hp₃)
  simp only [Pi.add_apply, hgp, h₀, sub_zero, zero_add] at key
  exact ⟨by omega, hD0 z (by omega)⟩

variable {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] {l : ℕ} {u : Fin l → Λ} {m : Fin l → ℤ × ℤ}
  {w : Fin l → S} {i₀ : Fin l}
  {K : ℂ → ∀ q : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

omit [Algebra (ZMod 2) Λ] in
/-- A triangle that misses the basepoint has weight one when the other values are one. -/
theorem triangleWeight_eq_one (hw₁ : ∀ i k, w i ∉ range (a k)) (hw₂ : ∀ i k, w i ∉ range (b k))
    (hw₃ : ∀ i k, w i ∉ range (c k)) (hu : ∀ i, i ≠ i₀ → u i = 1) {z : Gen a c}
    (t : Triangle a b c K x y z) (ht : IsTriangleMultiplicity (w i₀) t.1.1 0) :
    triangleWeight u a b c w K t = 1 := by
  simp only [triangleWeight, weight]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i = i₀
  · subst hi
    choose n hn hnu using fun j =>
      existsUnique_isTriangleMultiplicity (hw₁ j) (hw₂ j) (hw₃ j) t.1.1
    rw [triangleExponent, exponentOf_eq (n := n) (fun j r => ⟨hnu j r, fun e => e ▸ hn j⟩),
      ← hnu i 0 ht, Int.toNat_zero, pow_zero]
  · rw [hu i hi, one_pow]

/-- When the triangles of a label have weight one and are finitely many, its sum is their
number. -/
theorem coeff_labelledTriangles_eq_card {z : Gen a c}
    (hfin : (support (triangleWeight u a b c w K (x := x) (y := y) (v := z))).Finite) {p : ℤ × ℤ}
    (hfs : {t : Triangle a b c K x y z |
      (∑ i, triangleExponent a b c w t.1.1 i • m i) = p}.Finite)
    (hone : ∀ t : Triangle a b c K x y z,
      (∑ i, triangleExponent a b c w t.1.1 i • m i) = p → triangleWeight u a b c w K t = 1) :
    (labelledTriangles u a b c w K m x y z).coeff p =
      algebraMap (ZMod 2) Λ ({t : Triangle a b c K x y z |
        (∑ i, triangleExponent a b c w t.1.1 i • m i) = p}.ncard : ZMod 2) := by
  classical
  rw [labelledTriangles, triangleSum,
    coeff_finsum (show (support fun t : Triangle a b c K x y z =>
      triangleWeight (labelledValue u m) a b c w K t).Finite from
      finite_support_of_values (fun _ => weight_labelledValue_eq_zero u m) hfin)]
  simp only [triangleWeight, weight_labelledValue, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [finsum_eq_sum_of_support_subset _ (s := hfs.toFinset) fun t ht => by
      simp only [mem_support, ne_eq, ite_eq_right_iff, not_forall] at ht
      simpa using ht.1,
    map_natCast, ncard_eq_toFinset_card _ hfs, ← nsmul_one, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun t ht =>
    (if_pos (hfs.mem_toFinset.1 ht)).trans (hone t (hfs.mem_toFinset.1 ht))

/-- **The labelled sum at two tops.**  At a label that fixes the jump across the middle circle the
triangles of non-zero weight are those at the third top that vanish at the test points `E`. -/
theorem coeff_labelledTriangles_eq_single (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hba : Crosses b a) (hw₁ : ∀ i k, w i ∉ range (a k)) (hw₂ : ∀ i k, w i ∉ range (b k))
    (hw₃ : ∀ i k, w i ∉ range (c k)) (hx : HasMiddleJumps a b (w i₀) k₀ x) {D : Gen a c → ℕ}
    (hD : ∀ z (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) z₀.1 z.1) μ n,
      IsMaslovIndex (range ∘ a) (range ∘ c) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) (w i₀) φ n → μ = D z + 2 * n)
    (hD0 : ∀ z, D z = 0 → z = z₀)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 z₀.1}
    {f₀ : S → ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ 0)
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (h₀ : f₀ (w i₀) = 0)
    (hu : ∀ i, i ≠ i₀ → u i = 1)
    (hfin : ∀ z, (support (triangleWeight u a b c w K (x := x) (y := y) (v := z))).Finite)
    (hnn : ∀ (z : Gen a c) (t : Triangle a b c K x y z) n,
      IsTriangleMultiplicity (w i₀) t.1.1 n → 0 ≤ n)
    {p : ℤ × ℤ} {t₀ : ℝ} (hta₀ : ∀ i, b k₀ (Circle.exp t₀) ∉ range (a i))
    (htc₀ : ∀ i, b k₀ (Circle.exp t₀) ∉ range (c i))
    (hjump : ∀ (z : Gen a c) (t : Triangle a b c K x y z) f,
      HS.IsTriangleMultiplicities a b c t.1.1 f →
        (∑ i, triangleExponent a b c w t.1.1 i • m i) = p →
          ∃ j, HasJump f (b k₀) t₀ j ∧ HasJump f₀ (b k₀) t₀ j)
    {E : Set S}
    (hE : ∀ t : Triangle a b c K x y z₀,
      (∑ i, triangleExponent a b c w t.1.1 i • m i) = p ∧ IsTriangleMultiplicity (w i₀) t.1.1 0 ↔
        ∀ q ∈ E, IsTriangleMultiplicity q t.1.1 0)
    (hodd : Odd (Nat.card {t : Triangle a b c K x y z₀ //
      ∀ q ∈ E, IsTriangleMultiplicity q t.1.1 0}))
    (z : Gen a c) [Decidable (z = z₀)] :
    (labelledTriangles u a b c w K m x y z).coeff p = if z = z₀ then 1 else 0 := by
  classical
  let lab := fun {z : Gen a c} (t : Triangle a b c K x y z) =>
    ∑ i, triangleExponent a b c w t.1.1 i • m i
  -- a triangle of the label misses the basepoint and ends at the top
  have htop : ∀ (z : Gen a c) (t : Triangle a b c K x y z), lab t = p →
      IsTriangleMultiplicity (w i₀) t.1.1 0 ∧ z = z₀ := fun z t ht => by
    obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities t.1.1
    obtain ⟨j, hj, hj₀⟩ := hjump z t f hf ht
    have hfp := hf _ (hw₁ i₀) (hw₂ i₀) (hw₃ i₀)
    obtain ⟨h1, h2⟩ := multiplicity_eq_zero_of_jump ha hb hc hab hbc hac hba (hw₁ i₀) (hw₂ i₀)
      (hw₃ i₀) hx hD hD0 hμ₀ hf₀ h₀ t.1.2 hf (hnn z t _ hfp) hta₀ htc₀ hj hj₀
    exact ⟨by rwa [h1] at hfp, h2⟩
  have hone : ∀ (z : Gen a c) (t : Triangle a b c K x y z), lab t = p →
      triangleWeight u a b c w K t = 1 := fun z t ht =>
    triangleWeight_eq_one hw₁ hw₂ hw₃ hu t (htop z t ht).1
  by_cases hz : z = z₀
  swap
  · rw [if_neg hz]
    have hem : {t : Triangle a b c K x y z | lab t = p} = ∅ :=
      eq_empty_of_forall_notMem fun t ht => hz (htop z t ht).2
    rw [coeff_labelledTriangles_eq_card (hfin z) (hem ▸ finite_empty) (hone z), hem,
      ncard_empty, Nat.cast_zero, map_zero]
  subst hz
  rw [if_pos rfl]
  have hs : {t : Triangle a b c K x y z | ∀ q ∈ E, IsTriangleMultiplicity q t.1.1 0} =
      {t | lab t = p} := Set.ext fun t =>
    ⟨fun ht => ((hE t).2 ht).1, fun ht => (hE t).1 ⟨ht, (htop z t ht).1⟩⟩
  have hfs : {t : Triangle a b c K x y z | lab t = p}.Finite :=
    hs ▸ Set.finite_of_ncard_ne_zero (by rw [← Nat.card_coe_set_eq]; exact hodd.pos.ne')
  rw [coeff_labelledTriangles_eq_card (hfin z) hfs (hone z), ← hs, ← Nat.card_coe_set_eq]
  exact (congrArg _ (ZMod.natCast_eq_one_iff_odd.2 hodd)).trans (map_one _)

end FloerAnalysis.Surgery.Plus
