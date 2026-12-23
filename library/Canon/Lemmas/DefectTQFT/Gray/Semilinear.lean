/-
Functions cut out by finitely many affine sign conditions.
-/
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Canon.Lemmas.SimplicialComplex.SignSubdivision
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Sign.Basic

/-!
# Semilinear functions

A function on a vector space, with values in any type, is semilinear when finitely many affine
functions have signs that determine it. Labelled polyhedral pictures are such functions. They are
stable under precomposition with piecewise affine maps, and every finite complex has a subdivision
on whose open simplices a given semilinear function is constant.

## Main definitions and results

* `DefectTQFT.IsSemilinear f`.
* `DefectTQFT.IsSemilinear.comp`, `DefectTQFT.IsSemilinear.exists_subdivision`.
-/

open Set

namespace DefectTQFT

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {α β γ : Type*}

/-- The value of `f` is determined by the signs of finitely many affine functions. -/
def IsSemilinear (f : E → α) : Prop :=
  ∃ H : Finset (E →ᵃ[ℝ] ℝ), ∀ x y,
    (∀ h ∈ H, SignType.sign (h x) = SignType.sign (h y)) → f x = f y

namespace IsSemilinear

/-- A constant is semilinear. -/
theorem const (a : α) : IsSemilinear fun _ : E => a :=
  ⟨∅, fun _ _ _ => rfl⟩

/-- Post-composition keeps semilinearity. -/
theorem map {f : E → α} (hf : IsSemilinear f) (g : α → β) : IsSemilinear fun x => g (f x) := by
  obtain ⟨H, hH⟩ := hf
  exact ⟨H, fun x y h => congrArg g (hH x y h)⟩

/-- Two semilinear functions combine to a semilinear one. -/
theorem map₂ {f : E → α} {g : E → β} (hf : IsSemilinear f) (hg : IsSemilinear g)
    (φ : α → β → γ) : IsSemilinear fun x => φ (f x) (g x) := by
  classical
  obtain ⟨H, hH⟩ := hf
  obtain ⟨H', hH'⟩ := hg
  refine ⟨H ∪ H', fun x y h => ?_⟩
  show φ (f x) (g x) = φ (f y) (g y)
  rw [hH x y fun a ha => h a (Finset.mem_union_left H' ha),
    hH' x y fun a ha => h a (Finset.mem_union_right H ha)]

end IsSemilinear

/-- Along a preconnected set on which no two pieces cross, the piece taken does not change. -/
theorem eq_of_selection {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {ι : Type*} (A : Finset ι) (v : ι → X → ℝ) (f : X → ℝ) (hf : ContinuousOn f S)
    (hv : ∀ i ∈ A, ContinuousOn (v i) S) (hA : ∀ x ∈ S, ∃ i ∈ A, f x = v i x)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, ∀ x ∈ S, v i x = v j x → ∀ y ∈ S, v i y = v j y)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {i : ι} (hi : i ∈ A) (hxi : f x = v i x) :
    f y = v i y := by
  classical
  let B := A.filter fun j => v j x ≠ v i x
  by_contra hne
  obtain ⟨j, hj, hyj⟩ := hA y hy
  have hjB : j ∈ B := Finset.mem_filter.2 ⟨hj, fun e => hne (by
    rw [hyj]; exact hsep j hj i hi x hx e y hy)⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hci : IsClosed {z : S | f z = v i z} :=
    isClosed_eq hf.domRestrict (hv i hi).domRestrict
  have hco : IsClosed (⋃ j ∈ B, {z : S | f z = v j z}) :=
    B.finite_toSet.isClosed_biUnion fun k hk =>
      isClosed_eq hf.domRestrict (hv k (Finset.mem_filter.1 hk).1).domRestrict
  have hcompl : {z : S | f z = v i z}ᶜ = ⋃ j ∈ B, {z : S | f z = v j z} := by
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro hz
      obtain ⟨k, hk, hzk⟩ := hA z z.2
      exact ⟨k, Finset.mem_filter.2 ⟨hk, fun e => hz (by
        rw [hzk]; exact hsep k hk i hi x hx e z z.2)⟩, hzk⟩
    · rintro ⟨k, hk, hzk⟩ hz
      obtain ⟨hkA, hk'⟩ := Finset.mem_filter.1 hk
      exact hk' (hsep k hkA i hi z z.2 (hzk.symm.trans hz) x hx)
  have hopen : IsOpen {z : S | f z = v i z} := by
    rw [← isClosed_compl_iff, hcompl]; exact hco
  have hne' : ({z : S | f z = v i z} : Set S).Nonempty := ⟨⟨x, hx⟩, hxi⟩
  have huniv : {z : S | f z = v i z} = univ := IsClopen.eq_univ ⟨hci, hopen⟩ hne'
  exact hne (show (⟨y, hy⟩ : S) ∈ {z : S | f z = v i z} by rw [huniv]; trivial)

/-- The points at which given affine functions have given signs form a convex set. -/
theorem convex_sameSign (D : Finset (E →ᵃ[ℝ] ℝ)) (x : E) :
    Convex ℝ {z | ∀ d ∈ D, SignType.sign (d z) = SignType.sign (d x)} := by
  have key : ∀ d : E →ᵃ[ℝ] ℝ, Convex ℝ {z | SignType.sign (d z) = SignType.sign (d x)} := by
    intro d
    rcases lt_trichotomy (d x) 0 with h | h | h
    · simp only [sign_neg h, sign_eq_neg_one_iff]
      exact (convex_Iio (0 : ℝ)).affine_preimage d
    · simp only [h, sign_zero, sign_eq_zero_iff]
      exact (convex_singleton (0 : ℝ)).affine_preimage d
    · simp only [sign_pos h, sign_eq_one_iff]
      exact (convex_Ioi (0 : ℝ)).affine_preimage d
  intro u hu w hw a b ha hb hab d hd
  exact key d (hu d hd) (hw d hd) ha hb hab

variable [FiniteDimensional ℝ E]

/-- The sign of a piecewise affine function is semilinear. -/
theorem IsPiecewiseAffine.isSemilinear_sign {f : E → ℝ} (hf : IsPiecewiseAffine f) :
    IsSemilinear fun x => SignType.sign (f x) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  let D : Finset (E →ᵃ[ℝ] ℝ) := A ∪ (A ×ˢ A).image fun p => p.1 - p.2
  refine ⟨D, fun x y h => ?_⟩
  obtain ⟨a, ha, hxa⟩ := hA x
  have hS := (convex_sameSign D x).isPreconnected
  have hsep : ∀ i ∈ A, ∀ j ∈ A, ∀ z ∈ {z | ∀ d ∈ D, SignType.sign (d z) = SignType.sign (d x)},
      i z = j z →
        ∀ w ∈ {z | ∀ d ∈ D, SignType.sign (d z) = SignType.sign (d x)}, i w = j w := by
    intro i hi j hj z hz e w hw
    have hd : i - j ∈ D :=
      Finset.mem_union_right A (Finset.mem_image.2 ⟨(i, j), Finset.mk_mem_product hi hj, rfl⟩)
    have h1 := (hw _ hd).trans (hz _ hd).symm
    rw [AffineMap.coe_sub, Pi.sub_apply, Pi.sub_apply, e, sub_self, sign_zero,
      sign_eq_zero_iff] at h1
    exact sub_eq_zero.1 h1
  have hy : f y = a y :=
    eq_of_selection hS A (fun i z => i z) f hf.continuous.continuousOn
      (fun i _ => (AffineMap.continuous_of_finiteDimensional i).continuousOn)
      (fun z _ => hA z) hsep (fun d _ => rfl) (fun d hd => (h d hd).symm) ha hxa
  show SignType.sign (f x) = SignType.sign (f y)
  rw [hxa, hy]
  exact h a (Finset.mem_union_left _ ha)

/-- Semilinear functions composed with piecewise affine maps are semilinear. -/
theorem IsSemilinear.comp [FiniteDimensional ℝ F] {f : F → α} (hf : IsSemilinear f) {T : E → F}
    (hT : IsPiecewiseAffine T) : IsSemilinear fun x => f (T x) := by
  classical
  obtain ⟨H, hH⟩ := hf
  have hg : ∀ h : F →ᵃ[ℝ] ℝ, IsSemilinear fun x => SignType.sign (h (T x)) := fun h =>
    IsPiecewiseAffine.isSemilinear_sign
      ((IsPiecewiseAffine.of_affine h (AffineMap.continuous_of_finiteDimensional h)).comp hT)
  choose D hD using hg
  refine ⟨H.biUnion D, fun x y e => hH _ _ fun h hh => hD h x y fun d hd => e d ?_⟩
  exact Finset.mem_biUnion.2 ⟨h, hh, hd⟩

omit [FiniteDimensional ℝ E] in
/-- On each open simplex of a suitable subdivision of a finite complex a semilinear function is
constant: it takes one value on all points of a closed simplex off its proper faces. -/
theorem IsSemilinear.exists_subdivision {f : E → α} (hf : IsSemilinear f)
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
      (∀ σ ∈ T.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ σ ∈ T.faces, ∀ w w' : E → ℝ, (∀ v ∈ σ, 0 < w v) → (∀ v ∈ σ, 0 < w' v) →
        ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 →
        f (∑ v ∈ σ, w v • v) = f (∑ v ∈ σ, w' v • v) := by
  classical
  obtain ⟨H, hH⟩ := hf
  obtain ⟨T, hT, hsp, href, hsign⟩ :=
    Geometry.SimplicialComplex.exists_subdivision_sign_of_finite K hK H.finite_toSet
  refine ⟨T, hT, hsp, href, fun σ hσ w w' hw hw' hw1 hw1' => hH _ _ fun h hh => ?_⟩
  have key : ∀ u : E → ℝ, (∀ v ∈ σ, 0 < u v) → ∑ v ∈ σ, u v = 1 →
      h (∑ v ∈ σ, u v • v) = ∑ v ∈ σ, u v * h v := fun u _ hu1 => by
    rw [← σ.affineCombination_eq_linear_combination (fun v => v) u hu1,
      σ.map_affineCombination _ u hu1 h, σ.affineCombination_eq_linear_combination _ u hu1]
    rfl
  rw [key w hw hw1, key w' hw' hw1']
  by_cases h0 : ∀ v ∈ σ, h v = 0
  · simp +contextual [h0]
  push Not at h0
  obtain ⟨v₀, hv₀, hne⟩ := h0
  rcases hsign σ hσ h hh with hs | hs
  · have hv : ∀ v ∈ σ, 0 ≤ h v := fun v hv => hs v (subset_convexHull ℝ _ hv)
    have pos : ∀ u : E → ℝ, (∀ v ∈ σ, 0 < u v) → 0 < ∑ v ∈ σ, u v * h v := fun u hu =>
      Finset.sum_pos' (fun v hv' => mul_nonneg (hu v hv').le (hv v hv'))
        ⟨v₀, hv₀, mul_pos (hu v₀ hv₀) (lt_of_le_of_ne (hv v₀ hv₀) hne.symm)⟩
    rw [sign_pos (pos w hw), sign_pos (pos w' hw')]
  · have hv : ∀ v ∈ σ, h v ≤ 0 := fun v hv => hs v (subset_convexHull ℝ _ hv)
    have neg : ∀ u : E → ℝ, (∀ v ∈ σ, 0 < u v) → ∑ v ∈ σ, u v * h v < 0 := fun u hu =>
      Finset.sum_neg' (fun v hv' => mul_nonpos_of_nonneg_of_nonpos (hu v hv').le (hv v hv'))
        ⟨v₀, hv₀, mul_neg_of_pos_of_neg (hu v₀ hv₀) (lt_of_le_of_ne (hv v₀ hv₀) hne)⟩
    rw [sign_neg (neg w hw), sign_neg (neg w' hw')]

end DefectTQFT
