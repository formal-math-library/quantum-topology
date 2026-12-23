import Canon.AlgebraicGeometry.Prestack.Conventions.IdealSheafDilatation
import Canon.Models.DilatationModels
import Canon.Models.IntPolyCover
import Canon.Models.PuncturedPlaneIntPoly

namespace AlgebraicGeometry.DilatationSanity

open CategoryTheory Limits Polynomial IntPolyTwoX IdealSheafModels DilatationModels Ideal
  Scheme.IdealSheafData

/-- Example (the source's hypotheses hold here): `Z_E = V(2)` is an effective Cartier divisor
on `Spec ℤ[X]`, cut on the whole line by the non-zero-divisor `2`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the condition that `Z_E` be an effective Cartier divisor).
Catalogue: rt-def-affine-blow-up. -/
theorem row1_isEffectiveCartier : 𝓔₁.IsEffectiveCartier := fun x =>
  ⟨U₁, 2, show x ∈ (⊤ : Z₁.Opens) from trivial, two_mem_nonZeroDivisors_top, 𝓔₁_ideal U₁⟩

/-- (non-example): the zero ideal sheaf (`Z_E = Z`) is not an effective Cartier divisor: on
a non-empty affine open, `(f) = 0` forces `f = 0`, a zero divisor.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row2_not_isEffectiveCartier_bot : ¬ (⊥ : Z₁.IdealSheafData).IsEffectiveCartier := by
  intro h
  obtain ⟨U, f, hx, hnzd, hf⟩ := h (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ[X])
  have hf0 : f ∈ (⊥ : Z₁.IdealSheafData).ideal U := by
    rw [hf]
    exact Ideal.mem_span_singleton_self f
  have hf0' : f = 0 := by simpa using hf0
  subst hf0'
  have : Nonempty (U : Z₁.Opens) := ⟨⟨_, hx⟩⟩
  exact zero_notMem_nonZeroDivisors hnzd

/-- (application, the charts agree on overlaps, at a proper open): in the piece of the blow-up
over the basic open `D(X + 1)`, on which `Z_E` is cut by `2`, the preimage of the affine blow-up is
the chart `D₊(2·X)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row3_preimage_dilatationOpen :
    idealSheafBlowupι 𝓘₁ V₁ ⁻¹ᵁ dilatationOpen 𝓔₁ 𝓘₁ 𝓔₁_le_𝓘₁ =
      Proj.basicOpen (𝓘₁.ideal V₁).reesGrading
        (reesElem (mem_ideal_of_ideal_eq_span 𝓔₁_le_𝓘₁ (𝓔₁_ideal V₁))) :=
  preimage_idealSheafBlowupι_dilatationOpen 𝓔₁_le_𝓘₁ V₁ (𝓔₁_ideal V₁)

/-- (application): the chart `Spec Γ(D(X + 1))[(2, X)/2] → Dil` over the basic open
`D(X + 1)`, followed by the structure map, is the standing affine blow-up followed by
`Spec Γ(D(X + 1)) ≅ D(X + 1) ⊆ Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row4_chart_toBase :
    idealSheafDilatationChart 𝓔₁_le_𝓘₁ V₁ (𝓔₁_ideal V₁) ≫
        idealSheafDilatationToBase 𝓔₁ 𝓘₁ 𝓔₁_le_𝓘₁ =
      affineBlowup (𝓘₁.ideal V₁) 2 ≫ V₁.2.fromSpec :=
  idealSheafDilatationChart_toBase 𝓔₁_le_𝓘₁ V₁ (𝓔₁_ideal V₁)

/-- Example (the chart over an affine `Z`): over `Spec ℤ[X]` with `E = V(2)`, the
chart `Spec ℤ[X][(2, X)/2] → Dil` is an isomorphism, and it lies over `Spec ℤ[X]` through the
standing affine blow-up.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394 (the description of the affine blow-up of an affine scheme).
Catalogue: rt-def-affine-blow-up. -/
theorem row5_isoOfAffine :
    IsIso (idealSheafDilatationChart 𝓔₁_le_𝓘₁ U₁ (𝓔₁_ideal U₁)) ∧
      (idealSheafDilatationIsoOfAffine 𝓔₁_le_𝓘₁ U₁.2 (𝓔₁_ideal U₁)).hom ≫
          idealSheafDilatationToBase 𝓔₁ 𝓘₁ 𝓔₁_le_𝓘₁ =
        affineBlowup (𝓘₁.ideal U₁) 2 ≫ U₁.2.fromSpec :=
  ⟨isIso_idealSheafDilatationChart_top 𝓔₁_le_𝓘₁ U₁.2 (𝓔₁_ideal U₁),
    idealSheafDilatationChart_toBase 𝓔₁_le_𝓘₁ U₁ (𝓔₁_ideal U₁)⟩

/-- The affine blow-up of `Spec ℤ[X]` along `V((2, X))` with respect to
`V(2)` is an affine scheme.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394 (⸤affine blow-up⸥).
Catalogue: rt-def-affine-blow-up. -/
theorem row6_isAffine : IsAffine (idealSheafDilatation 𝓔₁ 𝓘₁ 𝓔₁_le_𝓘₁) :=
  IsAffine.of_isIso (idealSheafDilatationIsoOfAffine 𝓔₁_le_𝓘₁ U₁.2 (𝓔₁_ideal U₁)).inv

/-- Example (the residual on a piece): on the piece over `D(X + 1)` the residual `Z̃_E`
is `V₊(2·X)` (`reesResidual`); it is closed.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (where `Z̃_E` is named). The
tilde in `Z̃_E` is the notation of `dilatationResidual`.
Catalogue: rt-def-affine-blow-up. -/
theorem row7_residual_piece :
    idealSheafBlowupι 𝓘₁ V₁ ⁻¹' dilatationResidual 𝓔₁ 𝓘₁ 𝓔₁_le_𝓘₁ =
        reesResidual (𝓘₁.ideal V₁) (mem_ideal_of_ideal_eq_span 𝓔₁_le_𝓘₁ (𝓔₁_ideal V₁)) ∧
      IsClosed (dilatationResidual 𝓔₁ 𝓘₁ 𝓔₁_le_𝓘₁) :=
  ⟨preimage_idealSheafBlowupι_dilatationResidual 𝓔₁_le_𝓘₁ V₁ (𝓔₁_ideal V₁),
    isClosed_dilatationResidual 𝓔₁_le_𝓘₁⟩

/-- Cartier regime: every point of the blow-up of `Spec ℤ[X]` along
`V((2, X))` lies on a piece over an affine open on which `V(2)` is cut by one non-zero-divisor, and
it lies on `Z̃_E` exactly when it lies on `V₊(f·X)` there.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row8_residual_glued (y : idealSheafBlowup 𝓘₁) :
    (∃ (U : Z₁.affineOpens) (f : Γ(Z₁, U)), f ∈ nonZeroDivisors Γ(Z₁, U) ∧
      𝓔₁.ideal U = Ideal.span {f} ∧ y ∈ Set.range (idealSheafBlowupι 𝓘₁ U)) ∧
    (y ∈ dilatationResidual 𝓔₁ 𝓘₁ 𝓔₁_le_𝓘₁ ↔
      ∃ (U : Z₁.affineOpens) (f : Γ(Z₁, U)) (hf : 𝓔₁.ideal U = Ideal.span {f})
        (y' : Proj (𝓘₁.ideal U).reesGrading), idealSheafBlowupι 𝓘₁ U y' = y ∧
          y' ∈ reesResidual (𝓘₁.ideal U) (mem_ideal_of_ideal_eq_span 𝓔₁_le_𝓘₁ hf)) :=
  ⟨exists_mem_range_idealSheafBlowupι row1_isEffectiveCartier y,
    mem_dilatationResidual_iff 𝓔₁_le_𝓘₁ row1_isEffectiveCartier y⟩

/-- Application (the chart depends only on `(f)`): in the blow-up of `ℤ[X]` along `(2, X)`, the
charts `D₊(2·X)` and `D₊(−2·X)` agree, since `(2) = (−2)` as ideals.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row9_basicOpen_neg :
    Proj.basicOpen I₀.reesGrading (reesElem (Ideal.subset_span (Set.mem_insert 2 _) :
        (2 : ℤ[X]) ∈ I₀)) =
      Proj.basicOpen I₀.reesGrading (reesElem (I₀.neg_mem_iff.mpr
        (Ideal.subset_span (Set.mem_insert 2 _)) : (-2 : ℤ[X]) ∈ I₀)) :=
  basicOpen_reesElem_eq _ _ (Ideal.span_singleton_neg 2).symm

/-- Computed property of the ideal sheaf of an ideal: the ideal sheaf of `(2, X)` on `Spec ℤ[X]`
is proper on global sections (a reading that takes the unit ideal fails): `1` would map to
`1 ∈ ℤ/2` under `ℤ[X] → ℤ/2`, `X ↦ 0`, which kills `(2, X)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row10_idealSheafOfIdeal_ne_top :
    (idealSheafOfIdeal I₀).ideal ⟨⊤, isAffineOpen_top _⟩ ≠ ⊤ := by
  rw [idealSheafOfIdeal_ideal_top]
  intro h
  have hI : I₀ = ⊤ := by
    have := congrArg (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).hom.hom) h
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id,
      Ideal.map_top] at this
    exact this
  have h1 : (1 : ℤ[X]) ∈ I₀ := hI ▸ Submodule.mem_top
  have h2 := Ideal.mem_map_of_mem ρ₀ h1
  rw [map_ρ₀_I₀, map_one, Ideal.mem_bot] at h2
  exact one_ne_zero h2

/-- Application, the two gluings agree: over `Spec ℤ[X]` with `I = (2, X)` and the cover
by `D(3)`, `D(X + 1)`, `D(5)`, the blow-up glued over that cover and the blow-up glued over all
affine opens are isomorphic over `Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row11_gluings_agree :
    (reesBlowupGluedIsoIdealSheafBlowup I₀ IntPolyCover.g₀ IntPolyCover.span_range_g₀).hom ≫
        idealSheafBlowupToBase (idealSheafOfIdeal I₀) =
      (reesBlowupGluedIso I₀ IntPolyCover.g₀ IntPolyCover.span_range_g₀).hom ≫ reesBlowup I₀ :=
  reesBlowupGluedIsoIdealSheafBlowup_hom_toBase I₀ _ _

/-- Application, the unit ideal: for `ℤ[X]` and the unit ideal the chart `D₊(1·X)` is the
whole blow-up, the blow-up `Proj ⨁ₙ ℤ[X]ⁿ → Spec ℤ[X]` is an isomorphism, and so is the affine
blow-up `affineBlowup ⊤ 1`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row12_unit_ideal :
    Proj.basicOpen (⊤ : Ideal ℤ[X]).reesGrading
        (reesElem (Submodule.mem_top : (1 : ℤ[X]) ∈ ⊤)) = ⊤ ∧
      IsIso (reesBlowup (⊤ : Ideal ℤ[X])) ∧ IsIso (affineBlowup (⊤ : Ideal ℤ[X]) 1) :=
  ⟨basicOpen_reesElem_one_top, isIso_reesBlowup_top, isIso_affineBlowup_top_one⟩

/-- Application at the punctured plane, a scheme that is not affine (that is not proved in
these files): the blow-up of the punctured plane
`D(X) ∪ D(Y)` of `Spec ℤ[X][Y]` along the unit ideal sheaf is the punctured plane.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row13_unit_ideal_sheaf_plane :
    IsIso (idealSheafBlowupToBase (⊤ : PuncturedPlane.U₂.toScheme.IdealSheafData)) :=
  isIso_idealSheafBlowupToBase_top _

/-- (computed property): the blow-up of `Spec ℤ[X]` along the unit ideal sheaf has a point
(the image of the generic point under the inverse of `idealSheafBlowupTopIso`); a reading that
takes the empty centre for the whole line, whose blow-up `Proj ⨁ₙ 0ⁿ` is empty, fails.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row14_unit_ideal_sheaf_nonempty :
    Nonempty (idealSheafBlowup (⊤ : Z₁.IdealSheafData)) :=
  ⟨(idealSheafBlowupTopIso Z₁).inv (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ[X])⟩

/-- Application (the `S`-layer): `Spec ℤ[X]` over itself is `E`-regular for `E = V(2)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row15_isRegularAlong : Scheme.Hom.IsRegularAlong (𝟙 Z₁) 𝓔₁ :=
  (isRegularAlong_id_iff 𝓔₁).mpr row1_isEffectiveCartier

/-- (computed property, the `S`-layer): the affine blow-up of the `Spec ℤ[X]`-scheme
`Spec ℤ[X]` with centre `V((2, X))` with respect to `V(2)` is affine.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row16_dilatationAlong_isAffine :
    IsAffine (dilatationAlong (𝟙 Z₁) 𝓔₁ 𝓘₁ (by
      rw [Scheme.IdealSheafData.comap_id]
      exact 𝓔₁_le_𝓘₁)) :=
  IsAffine.of_isIso ((dilatationAlongIdIso 𝓔₁ 𝓘₁ _ 𝓔₁_le_𝓘₁).hom ≫
    (idealSheafDilatationIsoOfAffine 𝓔₁_le_𝓘₁ U₁.2 (𝓔₁_ideal U₁)).inv)

end AlgebraicGeometry.DilatationSanity
