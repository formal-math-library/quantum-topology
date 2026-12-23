/-
The vacuum sector axiom at the two ends of a fusion of defects.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.CornerDouble
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.FusedExpectation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.TensorEnds
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable

/-!
# The vacuum sector axiom at the ends of a fused interval

In the tensor product of two vacuum sectors the axiom holds at each end of the two longer
intervals. The resolution of the fusion into the tensor product and the expectation onto the fused
defect carry it to the algebra that the two upper halves generate on the fusion.

## Main results

* `FieldTheoryResults.ConformalNets.extendsToDouble_fused_lo`: the white end.
* `FieldTheoryResults.ConformalNets.extendsToDouble_fused_hi`: the black end.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval TopologicalSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {H : Sector D D}
  {K : Sector E E}

/-- A double carried by an algebra is carried by the same algebra under another name. -/
theorem extendsToDouble_congr {A₀ : Net} {J P : Interval} {σ τ : Interval.Emb J P} {X : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {M M' : VonNeumannAlgebra X}
    (hM : M = M') {j : (A₀.alg J).Elements → M.toStarSubalgebra}
    {j' : (A₀.alg J).Elements → M'.toStarSubalgebra}
    (hj : ∀ a, (j a : X →L[ℂ] X) = j' a) (h : A₀.ExtendsToDouble ⟨X, M⟩ j σ τ) :
    A₀.ExtendsToDouble ⟨X, M'⟩ j' σ τ := by
  subst hM
  rwa [show j' = j from funext fun a => Subtype.ext (hj a).symm]

/-- An adjoint in an algebra is the adjoint in a larger one. -/
theorem mk_eq_star_mk {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {M M' : VonNeumannAlgebra X} (h : M ≤ M') {a b : M.toStarSubalgebra} (hab : a = star b) :
    (⟨a, h a.2⟩ : M'.toStarSubalgebra) = star ⟨b, h b.2⟩ :=
  Subtype.ext (congrArg Subtype.val hab :)

/-- **The axiom at the white end of a fusion.** -/
theorem extendsToDouble_fused_lo (hA : A.IsConformal) (hB : B.IsConformal) (hf : B.IsFinite)
    (hD : D.IsDefect) (hE : E.IsDefect) (hH : H.IsVacuum)
    [SeparableSpace H.space] [SeparableSpace K.space] (G : Sector.Gluing H K)
    (N : VonNeumannAlgebra G.space)
    (hN : N.IsGeneratedBy ({T | ∃ x ha, T = G.product.mapFirst G.product
        (H.upper _ isUpper_leftPart x) ha} ∪
      {T | ∃ y hb, T = G.product.mapSecond G.product (K.upper _ isUpper_rightPart y) hb}))
    {m : ℝ} (h : standard.lo < m) (h' : m < 0) (hJ : (standard.toInterval.initial h).IsWhite)
    (j : (A.alg (standard.toInterval.initial h)).Elements → N.toStarSubalgebra)
    (hj : ∀ a ha, (j a : G.space →L[ℂ] G.space) =
      G.product.mapFirst G.product (H.white _ hJ a) ha) :
    A.ExtendsToDouble ⟨G.space, N⟩ j
        (Interval.Emb.incl (J := (standard.toInterval.initial h).doubleLo)
          (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
        (standard.toInterval.initial h).reflectLo := by
  let L₁ : BiInterval := ⟨⟨-1, 11 / 6, by norm_num⟩, by norm_num, by norm_num, true⟩
  let L₂ : BiInterval := ⟨⟨-(11 / 6), 1, by norm_num⟩, by norm_num, by norm_num, true⟩
  have hL₁ : L₁.IsUpper := ⟨rfl, by norm_num [L₁], by norm_num [L₁]⟩
  have hL₂ : L₂.IsUpper := ⟨rfl, by norm_num [L₂], by norm_num [L₂]⟩
  obtain ⟨ν, T', ρ, κ, R, hT', hab, hρT, hρN, hR, hRN, hEN, hfaith, -⟩ :=
    exists_fused_expectation hB hf hD hE G N hN hL₁ hL₂ rfl rfl rfl rfl
  have := hB.separable gluingInterval
  have := StandardForm.separableSpace G.std
  have : SeparableSpace H.firstBimodule.space := ‹SeparableSpace H.space›
  have : SeparableSpace K.secondBimodule.space := ‹SeparableSpace K.space›
  have : SeparableSpace G.space := G.product.separableSpace
  have : SeparableSpace (HilbertTensor H.space K.space) := HilbertTensor.separableSpace
  let j₀ : (A.alg (standard.toInterval.initial h)).Elements →
      (spatialTensor (IsNormalMap.range (H.upper L₁ hL₁) (H.upper_normal L₁ hL₁))
        (IsNormalMap.range (K.upper L₂ hL₂) (K.upper_normal L₂ hL₂))).toStarSubalgebra :=
    fun a => leftFactor _ ⟨H.upper L₁ hL₁ (D.white (L₁.initialWhite h h') a),
      IsNormalMap.mem_range.2 ⟨_, rfl⟩⟩
  have hw : ∀ a, (j₀ a : HilbertTensor H.space K.space →L[ℂ] _) = leftAmp (H.white _ hJ a) :=
    fun a => congrArg leftAmp (H.upper_white hJ hL₁ (le_refl (-1 : ℝ)) a)
  have ha : ∀ a n, H.white _ hJ a ∘L (H.firstBimodule.right n).unop =
      (H.firstBimodule.right n).unop ∘L H.white _ hJ a := fun a n =>
    H.white_black_comm hJ isBlack_gluingBlack a (B.map toGluingBlack n)
  have hone : ∀ n, (1 : K.space →L[ℂ] K.space) ∘L K.secondBimodule.left n =
      K.secondBimodule.left n ∘L (1 : K.space →L[ℂ] K.space) := fun n => rfl
  have hint : ∀ i a v, T' i ((j a : G.space →L[ℂ] G.space) v) =
      (j₀ a : HilbertTensor H.space K.space →L[ℂ] _) (T' i v) := fun i a v => by
    have h1 := hab (H.white _ hJ a) 1 (fun J' hJ' y => H.white_black_comm hJ hJ' a y)
      (fun J' hJ' y => by rw [one_mul, mul_one]) (ha a) hone i v
    rw [hw, HilbertTensor.leftAmp_eq_map, ← h1, hj a (ha a)]
    exact congrArg (fun u => T' i (G.product.mapFirst G.product (H.white _ hJ a) (ha a) u))
      (DFunLike.congr_fun (G.product.ext_tmul
        (A := G.product.mapSecond G.product (1 : K.space →L[ℂ] K.space) hone) (B := 1)
        fun ξ η => (RelativeTensorProduct.mapSecond_tmul _ _ _ _ ξ η).trans rfl) v).symm
  have hj₀ : ∀ a, j₀ (star a) = star (j₀ a) := fun a => Subtype.ext <| by
    rw [StarMemClass.coe_star, hw, hw, map_star, HilbertTensor.leftAmp_eq_map,
      HilbertTensor.leftAmp_eq_map, HilbertTensor.star_map, star_one]
  have hj₁ : ∀ a, j (star a) = star (j a) := fun a => Subtype.ext <| by
    rw [StarMemClass.coe_star, hj a (ha a), hj (star a) (ha (star a)),
      show star (G.product.mapFirst G.product (H.white _ hJ a) (ha a)) =
        G.product.mapFirst G.product (star (H.white _ hJ a))
          (adjoint_comp_right (X := H.firstBimodule) (X' := H.firstBimodule) (ha a)) from
        G.product.adjoint_mapFirst G.product _ (ha a)]
    exact G.product.mapFirst_congr G.product (map_star (H.white _ hJ) a) _ _
  refine extendsToDouble_of_expectation _ ρ hT' hρT N hρN hR hRN hEN hfaith hA ?_
    (j₀ := fun a => ⟨j₀ a, (commutant_commutant _).ge (j₀ a).2⟩)
    (fun a => mk_eq_star_mk (commutant_commutant _).ge (hj₀ a)) hj₁ hint ?_
  · refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun t ht => ?_
    · rintro _ ⟨x, rfl⟩
      exact (Interval.Emb.incl _ _ x).2
    · rintro _ ⟨x, rfl⟩
      exact ((standard.toInterval.initial h).reflectLo x).2
    · obtain ⟨h₁, h₂⟩ := ht
      rcases le_total t standard.lo with h₃ | h₃
      · refine Or.inr ⟨⟨2 * standard.lo - t, ?_, ?_⟩, sub_sub_cancel _ _⟩ <;>
          simp only [Interval.doubleLo, Interval.initial] at h₁ ⊢ <;> linarith
      · exact Or.inl ⟨⟨t, h₃, h₂⟩, rfl⟩
  · exact extendsToDouble_congr (commutant_commutant _).symm (fun a => rfl)
      (extendsToDouble_upper_tensor_lo _ hH hB hD hL₁ (le_refl (-1 : ℝ)) h h')

/-- **The axiom at the black end of a fusion.** -/
theorem extendsToDouble_fused_hi (hC : C.IsConformal) (hB : B.IsConformal) (hf : B.IsFinite)
    (hD : D.IsDefect) (hE : E.IsDefect) (hK : K.IsVacuum)
    [SeparableSpace H.space] [SeparableSpace K.space] (G : Sector.Gluing H K)
    (N : VonNeumannAlgebra G.space)
    (hN : N.IsGeneratedBy ({T | ∃ x ha, T = G.product.mapFirst G.product
        (H.upper _ isUpper_leftPart x) ha} ∪
      {T | ∃ y hb, T = G.product.mapSecond G.product (K.upper _ isUpper_rightPart y) hb}))
    {m : ℝ} (h : 0 < m) (h' : m < standard.hi) (hJ : (standard.toInterval.final h').IsBlack)
    (j : (C.alg (standard.toInterval.final h')).Elements → N.toStarSubalgebra)
    (hj : ∀ a hb, (j a : G.space →L[ℂ] G.space) =
      G.product.mapSecond G.product (K.black _ hJ a) hb) :
    C.ExtendsToDouble ⟨G.space, N⟩ j
        (Interval.Emb.incl (J := (standard.toInterval.final h').doubleHi) (le_refl m)
          (by simp only [Interval.doubleHi, Interval.final]; linarith))
        (standard.toInterval.final h').reflectHi := by
  let L₁ : BiInterval := ⟨⟨-1, 11 / 6, by norm_num⟩, by norm_num, by norm_num, true⟩
  let L₂ : BiInterval := ⟨⟨-(11 / 6), 1, by norm_num⟩, by norm_num, by norm_num, true⟩
  have hL₁ : L₁.IsUpper := ⟨rfl, by norm_num [L₁], by norm_num [L₁]⟩
  have hL₂ : L₂.IsUpper := ⟨rfl, by norm_num [L₂], by norm_num [L₂]⟩
  obtain ⟨ν, T', ρ, κ, R, hT', hab, hρT, hρN, hR, hRN, hEN, hfaith, -⟩ :=
    exists_fused_expectation hB hf hD hE G N hN hL₁ hL₂ rfl rfl rfl rfl
  have := hB.separable gluingInterval
  have := StandardForm.separableSpace G.std
  have : SeparableSpace H.firstBimodule.space := ‹SeparableSpace H.space›
  have : SeparableSpace K.secondBimodule.space := ‹SeparableSpace K.space›
  have : SeparableSpace G.space := G.product.separableSpace
  have : SeparableSpace (HilbertTensor H.space K.space) := HilbertTensor.separableSpace
  let j₀ : (C.alg (standard.toInterval.final h')).Elements →
      (spatialTensor (IsNormalMap.range (H.upper L₁ hL₁) (H.upper_normal L₁ hL₁))
        (IsNormalMap.range (K.upper L₂ hL₂) (K.upper_normal L₂ hL₂))).toStarSubalgebra :=
    fun a => rightFactor _ ⟨K.upper L₂ hL₂ (E.black (L₂.finalBlack h h') a),
      IsNormalMap.mem_range.2 ⟨_, rfl⟩⟩
  have hw : ∀ a, (j₀ a : HilbertTensor H.space K.space →L[ℂ] _) = rightAmp (K.black _ hJ a) :=
    fun a => congrArg rightAmp (K.upper_black hJ hL₂ (le_refl (1 : ℝ)) a)
  have hb : ∀ a n, K.black _ hJ a ∘L K.secondBimodule.left n =
      K.secondBimodule.left n ∘L K.black _ hJ a := fun a n =>
    (K.white_black_comm isWhite_gluingWhite hJ (B.map toGluingWhite n) a).symm
  have hone : ∀ n, (1 : H.space →L[ℂ] H.space) ∘L (H.firstBimodule.right n).unop =
      (H.firstBimodule.right n).unop ∘L (1 : H.space →L[ℂ] H.space) := fun n => rfl
  have hint : ∀ i a v, T' i ((j a : G.space →L[ℂ] G.space) v) =
      (j₀ a : HilbertTensor H.space K.space →L[ℂ] _) (T' i v) := fun i a v => by
    have h1 := hab 1 (K.black _ hJ a) (fun J' hJ' y => by rw [one_mul, mul_one])
      (fun J' hJ' y => (K.white_black_comm hJ' hJ y a).symm) hone (hb a) i v
    rw [hw, HilbertTensor.rightAmp_eq_map, ← h1, hj a (hb a)]
    exact congrArg (T' i) (DFunLike.congr_fun (G.product.mapFirst_one hone) _).symm
  have hj₀ : ∀ a, j₀ (star a) = star (j₀ a) := fun a => Subtype.ext <| by
    rw [StarMemClass.coe_star, hw, hw, map_star, HilbertTensor.rightAmp_eq_map,
      HilbertTensor.rightAmp_eq_map, HilbertTensor.star_map, star_one]
  have hj₁ : ∀ a, j (star a) = star (j a) := fun a => Subtype.ext <| by
    rw [StarMemClass.coe_star, hj a (hb a), hj (star a) (hb (star a)),
      show star (G.product.mapSecond G.product (K.black _ hJ a) (hb a)) =
        G.product.mapSecond G.product (star (K.black _ hJ a))
          (comm_left_adjoint (Y := K.secondBimodule) (hb a)) from
        G.product.adjoint_mapSecond _ (hb a) (comm_left_adjoint (Y := K.secondBimodule) (hb a))]
    exact G.product.mapSecond_congr (map_star (K.black _ hJ) a) _ _
  refine extendsToDouble_of_expectation _ ρ hT' hρT N hρN hR hRN hEN hfaith hC ?_
    (j₀ := fun a => ⟨j₀ a, (commutant_commutant _).ge (j₀ a).2⟩)
    (fun a => mk_eq_star_mk (commutant_commutant _).ge (hj₀ a)) hj₁ hint ?_
  · refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun t ht => ?_
    · rintro _ ⟨x, rfl⟩
      exact (Interval.Emb.incl _ _ x).2
    · rintro _ ⟨x, rfl⟩
      exact ((standard.toInterval.final h').reflectHi x).2
    · obtain ⟨h₁, h₂⟩ := ht
      rcases le_total t standard.hi with h₃ | h₃
      · exact Or.inl ⟨⟨t, h₁, h₃⟩, rfl⟩
      · refine Or.inr ⟨⟨2 * standard.hi - t, ?_, ?_⟩, sub_sub_cancel _ _⟩ <;>
          simp only [Interval.doubleHi, Interval.final] at h₂ ⊢ <;> linarith
  · exact extendsToDouble_congr (commutant_commutant _).symm (fun a => rfl)
      (extendsToDouble_upper_tensor_hi _ hK hB hE hL₂ (le_refl (1 : ℝ)) h h')

end FieldTheoryResults.ConformalNets

end
