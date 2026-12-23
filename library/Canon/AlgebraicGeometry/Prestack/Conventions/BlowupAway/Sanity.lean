import Canon.AlgebraicGeometry.Prestack.Conventions.BlowupAway

namespace AlgebraicGeometry.BlowupAwaySanity

open CategoryTheory Polynomial

local notation "P5" => Localization.Away (5 : ℤ[X])

/-- `6 ∈ (2)` in `ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem six_mem_span_two_X : (6 : ℤ[X]) ∈ Ideal.span {(2 : ℤ[X])} :=
  Ideal.mem_span_singleton.mpr ⟨3, by norm_num⟩

/-- The affine blow-up over a basic open, applied at `ℤ[X]`, `(2)`, `f = 6`, `g = 5`:
`Spec ℤ[X][1/5][(2)/6]` is the fibre product `D(5) ×_{Spec ℤ[X]} Spec ℤ[X][(2)/6]`, by an iso whose
composite with the first projection is `Spec` of the localisation map.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_iso_pullback_affineBlowup_six_five :
    ∃ e : Spec (CommRingCat.of (((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5)).dilatation
        (algebraMap ℤ[X] P5 6))) ≅
      Limits.pullback (affineBlowup (Ideal.span {(2 : ℤ[X])}) 6)
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] P5))),
      e.hom ≫ Limits.pullback.fst _ _ = Spec.map (CommRingCat.ofHom
        (Ideal.dilatationAwayMap (Ideal.span {(2 : ℤ[X])}) 6 5).toRingHom) :=
  ⟨(isPullback_affineBlowup_away (Ideal.span {(2 : ℤ[X])}) 6 5).isoPullback,
    (isPullback_affineBlowup_away (Ideal.span {(2 : ℤ[X])}) 6 5).isoPullback_hom_fst⟩

/-- The chart `D₊(6X)` of the blow-up of `Spec ℤ[X]` along `V(2)`, restricted over `D(5)`:
`Spec ℤ[X][1/5][(2)/6] ≅ D(5) ×_{Spec ℤ[X]} D₊(6X)`, the second projection being the blow-up
`affineBlowup` of `ℤ[X][1/5]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_iso_pullback_chart_six_five :
    ∃ e : Spec (CommRingCat.of (((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5)).dilatation
        (algebraMap ℤ[X] P5 6))) ≅
      Limits.pullback
        ((Proj.basicOpen (Ideal.span {(2 : ℤ[X])}).reesGrading
          (Ideal.reesElem six_mem_span_two_X)).ι ≫ reesBlowup (Ideal.span {(2 : ℤ[X])}))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] P5))),
      e.hom ≫ Limits.pullback.snd _ _ =
        affineBlowup ((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5))
          (algebraMap ℤ[X] P5 6) :=
  ⟨(isPullback_reesBlowup_chart_away 5 six_mem_span_two_X).isoPullback,
    (isPullback_reesBlowup_chart_away 5 six_mem_span_two_X).isoPullback_hom_snd⟩

/-- The map of Rees algebras `⨁ₙ (2)ⁿ → ⨁ₙ (2·ℤ[X][1/5])ⁿ` sends `6X` to `6X`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem coe_reesAwayHom_reesElem_six :
    ((Ideal.reesAwayHom (Ideal.span {(2 : ℤ[X])}) 5 (Ideal.reesElem six_mem_span_two_X) :
      reesAlgebra ((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5))) : P5[X]) =
        monomial 1 6 := by
  rw [Ideal.coe_reesAwayHom]
  change (monomial 1 (6 : ℤ[X])).map _ = _
  rw [map_monomial, map_ofNat]

/-- The map of Rees algebras makes `5` a unit: the degree-zero part of the target is
`ℤ[X][1/5]`, not `ℤ[X]` (a reading of the map as the identity of `⨁ₙ (2)ⁿ` would fail here).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isUnit_reesAwayHom_five :
    IsUnit (Ideal.reesAwayHom (Ideal.span {(2 : ℤ[X])}) 5
      (algebraMap ℤ[X] (reesAlgebra (Ideal.span {(2 : ℤ[X])})) 5)) := by
  have h : Ideal.reesAwayHom (Ideal.span {(2 : ℤ[X])}) 5
      (algebraMap ℤ[X] (reesAlgebra (Ideal.span {(2 : ℤ[X])})) 5) =
        algebraMap P5 (reesAlgebra ((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5)))
          (algebraMap ℤ[X] P5 5) := by
    apply Subtype.ext
    rw [Ideal.coe_reesAwayHom]
    change (C (5 : ℤ[X])).map _ = C _
    rw [map_C]
  rw [h]
  exact (IsLocalization.Away.algebraMap_isUnit (5 : ℤ[X])).map _

/-- The map of blow-ups lies over `Spec ℤ[X][1/5] → Spec ℤ[X]` (the square of the main theorem
commutes), at `I = (2) ⊆ ℤ[X]`, `g = 5`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupAwayMap_comp_reesBlowup_two_five :
    reesBlowupAwayMap (Ideal.span {(2 : ℤ[X])}) 5 ≫ reesBlowup (Ideal.span {(2 : ℤ[X])}) =
      reesBlowup ((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] P5)) :=
  (isPullback_reesBlowupAwayMap (Ideal.span {(2 : ℤ[X])}) 5).w

/-- The map of blow-ups pulls the chart `D₊(6X)` back to the chart `D₊(6X)` of the blow-up of
`Spec ℤ[X][1/5]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupAwayMap_preimage_basicOpen_six :
    reesBlowupAwayMap (Ideal.span {(2 : ℤ[X])}) 5 ⁻¹ᵁ
        Proj.basicOpen _ (Ideal.reesElem six_mem_span_two_X) =
      Proj.basicOpen _ (Ideal.reesElem (Ideal.mem_map_of_mem (algebraMap ℤ[X] P5)
        six_mem_span_two_X)) := by
  rw [reesBlowupAwayMap, Proj.map_preimage_basicOpen, Ideal.reesAwayHom_reesElem]

/-- **The blow-up over `D(5)`**, applied at `I = (2) ⊆ ℤ[X]`, `g = 5`:
`Bl_{V(2)}(Spec ℤ[X][1/5]) ≅ D(5) ×_{Spec ℤ[X]} Bl_{V(2)}(Spec ℤ[X])`, by an iso whose composite
with the first projection is `reesBlowupAwayMap`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_iso_pullback_reesBlowup_two_five :
    ∃ e : Proj ((Ideal.span {(2 : ℤ[X])}).map (algebraMap ℤ[X] P5)).reesGrading ≅
      Limits.pullback (reesBlowup (Ideal.span {(2 : ℤ[X])}))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] P5))),
      e.hom ≫ Limits.pullback.fst _ _ = reesBlowupAwayMap (Ideal.span {(2 : ℤ[X])}) 5 :=
  ⟨(isPullback_reesBlowupAwayMap (Ideal.span {(2 : ℤ[X])}) 5).isoPullback,
    (isPullback_reesBlowupAwayMap (Ideal.span {(2 : ℤ[X])}) 5).isoPullback_hom_fst⟩

/-- `2 ∈ (2)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem two_mem_span_two : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.mem_span_singleton_self 2

/-- `4 ∈ (2)`, so `V = V(2) ⊆ E = V(4)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem four_mem_span_two : (4 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
  Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩

/-- The blow-up of `Spec ℤ` along `V(2)` is its chart `D₊(2X)`: the basic open of `2X` is the
whole of `Proj (⨁ₙ (2)ⁿ)` (every element of positive degree is a multiple of a power of `2X`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem basicOpen_reesElem_two_eq_top :
    Proj.basicOpen (Ideal.span {(2 : ℤ)}).reesGrading (Ideal.reesElem two_mem_span_two) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [Proj.mem_basicOpen]
  intro h
  apply ProjectiveSpectrum.not_irrelevant_le
    (x : ProjectiveSpectrum (Ideal.span {(2 : ℤ)}).reesGrading)
  intro a ha
  rw [HomogeneousIdeal.mem_irrelevant_iff] at ha
  rw [← DirectSum.sum_support_decompose (Ideal.span {(2 : ℤ)}).reesGrading a]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    rw [GradedRing.proj_apply] at ha
    rw [ha]
    exact zero_mem _
  · set p := (DirectSum.decompose (Ideal.span {(2 : ℤ)}).reesGrading a i :
      reesAlgebra (Ideal.span {(2 : ℤ)})) with hp
    obtain ⟨c, hc⟩ := Ideal.mem_reesGrading_iff.mp
      (DirectSum.decompose (Ideal.span {(2 : ℤ)}).reesGrading a i).2
    have hci : c ∈ Ideal.span {(2 : ℤ)} ^ i := by
      have h' := p.2 i
      change (p : ℤ[X]).coeff i ∈ _ at h'
      rwa [← hc, coeff_monomial, if_pos rfl] at h'
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hci
    obtain ⟨d, rfl⟩ := hci
    have hpe : p = algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})) d *
        Ideal.reesElem two_mem_span_two ^ i := by
      apply Subtype.ext
      rw [← hc, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      change _ = C d * (monomial 1 (2 : ℤ)) ^ i
      rw [monomial_pow, C_mul_monomial, one_mul]
    change p ∈ _
    rw [hpe]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ h i hi)

/-- **The residual of the whole centre is empty.** For `E = V = V(2)` in `Spec ℤ`, the residual
divisor `V₊(2X)` has no point (a reading of the strict transform as the whole preimage of `Z_E`
would give the exceptional divisor instead).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesResidual_two_eq_empty :
    reesResidual (Ideal.span {(2 : ℤ)}) two_mem_span_two = ∅ := by
  have h := coe_basicOpen_reesElem_eq_compl_reesResidual two_mem_span_two
  rw [basicOpen_reesElem_two_eq_top] at h
  rw [← compl_compl (reesResidual _ _), ← h]
  exact Set.compl_univ

/-- With centre the whole divisor (`I = (2)`, `f = 2`) the affine blow-up algebra is the image
of `ℤ`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatation_span_two_two : (Ideal.span {(2 : ℤ)}).dilatation 2 = ⊥ := by
  refine le_bot_iff.mp (Algebra.adjoin_le ?_)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  dsimp only
  rw [map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  exact Subalgebra.algebraMap_mem _ r

/-- `2` is a unit of `ℤ[(2)/4]`: `2 · (2/4) = 1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isUnit_two_dilatation_four : IsUnit (2 : (Ideal.span {(2 : ℤ)}).dilatation 4) := by
  have h1 : (2 : (Ideal.span {(2 : ℤ)}).dilatation 4) *
      ⟨algebraMap ℤ (Localization.Away (4 : ℤ)) 2 * IsLocalization.Away.invSelf (4 : ℤ),
        Algebra.subset_adjoin ⟨2, two_mem_span_two, rfl⟩⟩ = 1 := by
    apply Subtype.ext
    change (2 : Localization.Away (4 : ℤ)) * (algebraMap ℤ _ 2 * IsLocalization.Away.invSelf 4) = 1
    have h := IsLocalization.Away.mul_invSelf (S := Localization.Away (4 : ℤ)) (4 : ℤ)
    rw [map_ofNat] at h ⊢
    linear_combination h
  exact ⟨⟨2, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

/-- `2` is not a unit of `ℤ[(2)/2] = ℤ`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_isUnit_two_dilatation_two : ¬ IsUnit (2 : (Ideal.span {(2 : ℤ)}).dilatation 2) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hmem : (v : Localization.Away (2 : ℤ)) ∈
      (⊥ : Subalgebra ℤ (Localization.Away (2 : ℤ))) := by
    rw [← dilatation_span_two_two]
    exact v.2
  obtain ⟨n, hn⟩ := Algebra.mem_bot.mp hmem
  have h1 := congrArg Subtype.val hv
  change (2 : Localization.Away (2 : ℤ)) * (v : Localization.Away (2 : ℤ)) = 1 at h1
  rw [← hn] at h1
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (2 : ℤ))) :=
    IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (show (2 : ℤ) ≠ 0 by norm_num))
  have h2 : (2 * n : ℤ) = 1 := hinj (by rw [map_mul, map_ofNat, map_one, h1])
  omega

/-- The chart `D₊(4X) ≅ Spec ℤ[(2)/4]` is not the whole blow-up of `Spec ℤ` along `V(2)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem basicOpen_reesElem_four_ne_top :
    Proj.basicOpen (Ideal.span {(2 : ℤ)}).reesGrading (Ideal.reesElem four_mem_span_two) ≠ ⊤ := by
  intro h4
  have heq := h4.trans basicOpen_reesElem_two_eq_top.symm
  let e : Spec (CommRingCat.of ((Ideal.span {(2 : ℤ)}).dilatation 4)) ≅
      Spec (CommRingCat.of ((Ideal.span {(2 : ℤ)}).dilatation 2)) :=
    dilatationChartIso four_mem_span_two ≪≫ eqToIso (congrArg (fun U => U.toScheme) heq) ≪≫
      (dilatationChartIso two_mem_span_two).symm
  let r : (Ideal.span {(2 : ℤ)}).dilatation 2 ≃+* (Ideal.span {(2 : ℤ)}).dilatation 4 :=
    (Scheme.Spec.preimageIso e).unop.commRingCatIsoToRingEquiv
  apply not_isUnit_two_dilatation_two
  have h := isUnit_two_dilatation_four.map r.symm.toRingHom
  rwa [map_ofNat] at h

/-- **The residual `V₊(4X)` is not empty**: its complement is the chart `D₊(4X)`, a proper open.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesResidual_four_nonempty :
    (reesResidual (Ideal.span {(2 : ℤ)}) four_mem_span_two).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  apply basicOpen_reesElem_four_ne_top
  apply TopologicalSpace.Opens.ext
  rw [coe_basicOpen_reesElem_eq_compl_reesResidual, h, Set.compl_empty]
  rfl

/-- **Every point over `V(4)` lies on the exceptional divisor** (the decomposition
`π⁻¹(Z_E) = Z̃_E ∪ Exc` applied at `ℤ`, `(2)`, `4`): `π⁻¹(Z_E) − Exc` is empty.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem mem_reesExceptional_of_four_mem
    (x : ProjectiveSpectrum (Ideal.span {(2 : ℤ)}).reesGrading)
    (hx : algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})) 4 ∈ x.asHomogeneousIdeal) :
    x ∈ reesExceptional (Ideal.span {(2 : ℤ)}) := by
  have hP := x.isPrime
  have h2 : algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})) 2 ∈ x.asHomogeneousIdeal := by
    have h22 : algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})) 2 *
        algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})) 2 ∈ x.asHomogeneousIdeal := by
      have h4 : (2 : ℤ) * 2 = 4 := by norm_num
      rw [← map_mul, h4]
      exact hx
    exact (hP.mem_or_mem h22).elim id id
  rcases (algebraMap_mem_iff_mem_reesResidual_or two_mem_span_two x).mp h2 with h | h
  · rw [reesResidual_two_eq_empty] at h
    exact absurd h (Set.notMem_empty x)
  · exact h

/-- **The residual and the closure readings part at `ℤ`, `(2)`, `4`.** The residual `V₊(4X)` has a
point, and every such point lies on the exceptional divisor; so `π⁻¹(Z_E) − Exc` is empty, and its
closure (the closure reading of `Z̃_E`) is empty, while the residual is not.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesResidual_four_ne_closure :
    (reesResidual (Ideal.span {(2 : ℤ)}) four_mem_span_two).Nonempty ∧
      reesResidual (Ideal.span {(2 : ℤ)}) four_mem_span_two ⊆
        reesExceptional (Ideal.span {(2 : ℤ)}) ∧
      closure {x : ProjectiveSpectrum (Ideal.span {(2 : ℤ)}).reesGrading |
        algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})) 4 ∈ x.asHomogeneousIdeal ∧
          x ∉ reesExceptional (Ideal.span {(2 : ℤ)})} = ∅ := by
  refine ⟨reesResidual_four_nonempty, fun x hx => ?_, ?_⟩
  · exact mem_reesExceptional_of_four_mem x
      ((algebraMap_mem_iff_mem_reesResidual_or four_mem_span_two x).mpr (Or.inl hx))
  · rw [closure_empty_iff, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxe⟩
    exact hxe (mem_reesExceptional_of_four_mem x hx)

end AlgebraicGeometry.BlowupAwaySanity
