import Canon.Lemmas.NewtonPolygon.ExposedFace
import Canon.Algebra.NewtonPolygon
import Canon.Skein.CharacterVariety.APolynomial

/-!
# Newton polygons of polynomials and of Laurent polynomials

A polynomial in `X 0` and `X 1` is a Laurent polynomial with no negative exponents. Its Newton
polygon is that of the family of its coefficients on `ℤ × ℤ`, and the directions of its sides are
the slopes of that polygon.
-/

open Set PlaneConvex

namespace MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- The Newton polygon of a polynomial in two variables is that of its family of coefficients
indexed by the exponent pairs in `ℤ × ℤ`. -/
theorem skeinNewtonPolygon_mapDomain_coeff (p : MvPolynomial (Fin 2) R) :
    Skein.newtonPolygon (Finsupp.mapDomain (fun e => ((e 0 : ℤ), (e 1 : ℤ)))
      (AddMonoidAlgebra.coeff p)) = newtonPolygon p := by
  classical
  have hinj : Function.Injective fun e : Fin 2 →₀ ℕ => ((e 0 : ℤ), (e 1 : ℤ)) := fun e e' h => by
    ext k
    fin_cases k
    · simpa using congrArg Prod.fst h
    · simpa using congrArg Prod.snd h
  rw [Skein.newtonPolygon, newtonPolygon, Finsupp.mapDomain_support_of_injective hinj,
    Finset.coe_image, image_image]
  simp
  rfl

/-- The direction of a side of the Newton polygon of a polynomial is a slope of that polygon. -/
theorem IsNewtonSide.isPolygonSlope {p : MvPolynomial (Fin 2) R} {u v : ℤ × ℤ}
    (h : p.IsNewtonSide u v) :
    Skein.IsPolygonSlope (newtonPolygon p) (v.1 - u.1) (v.2 - u.2) := by
  refine ⟨_, h.2, ⟨_, left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _,
    toReal_injective.ne h.1⟩, fun x hx y hy => ?_⟩
  obtain ⟨s, -, -, hs₁, hs₂⟩ := mem_segment_iff.1 hx
  obtain ⟨t, -, -, ht₁, ht₂⟩ := mem_segment_iff.1 hy
  exact ⟨t - s, by ext <;> simp [hs₁, hs₂, ht₁, ht₂] <;> ring⟩

/-- Every slope of the Newton polygon of a polynomial is the direction of one of its sides. -/
theorem exists_isNewtonSide_of_isPolygonSlope {p : MvPolynomial (Fin 2) R} {a b : ℤ}
    (h : Skein.IsPolygonSlope (newtonPolygon p) a b) :
    ∃ u v, p.IsNewtonSide u v ∧ (v.1 - u.1) * b = (v.2 - u.2) * a := by
  classical
  obtain ⟨B, hB, ⟨x, hx, y, hy, hxy⟩, hline⟩ := h
  obtain ⟨ℓ, hℓ⟩ := hB ⟨x, hx⟩
  have hd : 0 < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    obtain ⟨t, ht⟩ := hline x hx y hy
    by_contra hneg
    have ha : (a : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    have hb : (b : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    rw [ha, hb, Prod.mk_zero_zero, smul_zero, sub_eq_zero] at ht
    exact hxy ht.symm
  rw [newtonPolygon, image_support_eq] at hℓ
  set F := expPairs p
  have hxP := (hℓ ▸ hx : x ∈ _)
  have hle : ∀ s ∈ toReal '' (F : Set (ℤ × ℤ)), ℓ s ≤ ℓ x := fun s hs =>
    hxP.2 s (subset_convexHull ℝ _ hs)
  have hT : B ⊆ convexHull ℝ {s ∈ toReal '' (F : Set (ℤ × ℤ)) | ℓ s = ℓ x} := fun z hz => by
    have hzP := (hℓ ▸ hz : z ∈ _)
    exact mem_convexHull_maximizers (ℓ : ℝ × ℝ →ₗ[ℝ] ℝ) hle hzP.1
      (le_antisymm (hxP.2 z hzP.1) (hzP.2 x hxP.1))
  have hTB : ∀ s ∈ F, ℓ (toReal s) = ℓ x → toReal s ∈ B := fun s hs hsx => hℓ ▸
    ⟨subset_convexHull ℝ _ ⟨s, hs, rfl⟩, fun z hz => hsx ▸ hxP.2 z hz⟩
  set G := F.filter fun s => ℓ (toReal s) = ℓ x
  have hG : {s ∈ toReal '' (F : Set (ℤ × ℤ)) | ℓ s = ℓ x} = toReal '' (G : Set (ℤ × ℤ)) := by
    ext s
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hts⟩
      exact ⟨t, Finset.mem_filter.2 ⟨ht, hts⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, (Finset.mem_filter.1 ht).1, rfl⟩, (Finset.mem_filter.1 ht).2⟩
  rw [hG] at hT
  have hGne : G.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne] at hT
    simpa using hT hx
  set f : ℤ × ℤ → ℤ := fun s => a * s.1 + b * s.2
  obtain ⟨u, hu, humin⟩ := G.exists_min_image f hGne
  obtain ⟨v, hv, hvmax⟩ := G.exists_max_image f hGne
  have hGB : ∀ s ∈ G, toReal s ∈ B := fun s hs =>
    hTB s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
  obtain ⟨r, hr⟩ := hline _ (hGB u hu) _ (hGB v hv)
  simp only [toReal, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, smul_eq_mul] at hr
  obtain ⟨hr₁, hr₂⟩ := hr
  have hseg : ∀ s ∈ G, toReal s ∈ segment ℝ (toReal u) (toReal v) := fun s hs => by
    obtain ⟨t, ht⟩ := hline _ (hGB u hu) _ (hGB s hs)
    simp only [toReal, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, smul_eq_mul] at ht
    obtain ⟨ht₁, ht₂⟩ := ht
    have h₀ : ((f u : ℤ) : ℝ) ≤ f s := Int.cast_le.2 (humin s hs)
    have h₁ : ((f s : ℤ) : ℝ) ≤ f v := Int.cast_le.2 (hvmax s hs)
    simp only [f, Int.cast_add, Int.cast_mul] at h₀ h₁
    have e₀ : (a : ℝ) * s.1 + b * s.2 - (a * u.1 + b * u.2) = t * ((a : ℝ) ^ 2 + b ^ 2) := by
      linear_combination (a : ℝ) * ht₁ + (b : ℝ) * ht₂
    have e₁ : (a : ℝ) * v.1 + b * v.2 - (a * u.1 + b * u.2) = r * ((a : ℝ) ^ 2 + b ^ 2) := by
      linear_combination (a : ℝ) * hr₁ + (b : ℝ) * hr₂
    have ht0 : 0 ≤ t := le_of_mul_le_mul_right (by rw [zero_mul]; linarith) hd
    have htr : t ≤ r := le_of_mul_le_mul_right (by linarith) hd
    rw [mem_segment_iff]
    rcases (ht0.trans htr).eq_or_lt with hr0 | hr0
    · have ht : t = 0 := by linarith
      simp only [ht, zero_mul] at ht₁ ht₂
      exact ⟨0, le_rfl, zero_le_one, by simp only [toReal]; linarith,
        by simp only [toReal]; linarith⟩
    · refine ⟨t / r, div_nonneg ht0 hr0.le, (div_le_one hr0).2 htr, ?_, ?_⟩
      · simp only [toReal, hr₁]
        field_simp
        linarith
      · simp only [toReal, hr₂]
        field_simp
        linarith
  have huv : u ≠ v := by
    rintro rfl
    have hsub : B ⊆ {toReal u} := hT.trans <| convexHull_min
      (by rintro _ ⟨s, hs, rfl⟩; simpa using hseg s hs) (convex_singleton _)
    exact hxy ((hsub hx).trans (hsub hy).symm)
  refine ⟨u, v, ⟨huv, ?_⟩, ?_⟩
  · have : B = segment ℝ (toReal u) (toReal v) := Subset.antisymm
      (hT.trans <| convexHull_min (by rintro _ ⟨s, hs, rfl⟩; exact hseg s hs) (convex_segment _ _))
      ((hB.convex (convex_convexHull ℝ _)).segment_subset (hGB u hu) (hGB v hv))
    exact this ▸ hB
  · have : ((v.1 : ℝ) - u.1) * b = ((v.2 : ℝ) - u.2) * a := by rw [hr₁, hr₂]; ring
    exact_mod_cast this

end MvPolynomial
