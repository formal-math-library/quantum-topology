import Canon.AlgebraicGeometry.Prestack.Conventions.BlowupGlue
import Canon.Models.IntPolyTwoX
import Canon.Models.IntPolyCover
import Canon.Models.PuncturedPlaneIntPoly

namespace AlgebraicGeometry.BlowupGlueSanity

open CategoryTheory Limits Polynomial IntPolyTwoX IntPolyCover

/-- The instance is not degenerate: `I·(ℤ[X]_3)_{X+1} ≠ (1)`: the centre `V(2, X)` meets
`D(3(X + 1))`, as `ℤ[X] → ℤ/2`, `X ↦ 0`, kills `I` and inverts `3(X + 1)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem map_I₀_A₃₁_ne_top :
    I₀.map (algebraMap ℤ[X] A₃₁ : ℤ[X] →+* A₃₁) ≠ ⊤ := by
  have hu : IsUnit (ρ₀ (3 * (X + 1))) := ρ₀_three_mul ▸ isUnit_one
  let L : A₃₁ →+* ZMod 2 := IsLocalization.Away.lift (S := A₃₁) (3 * (X + 1)) hu
  have hL : L.comp (algebraMap ℤ[X] A₃₁) = ρ₀ := IsLocalization.Away.lift_comp (3 * (X + 1)) hu
  intro htop
  have h1 := Ideal.mem_map_of_mem L (htop ▸ Submodule.mem_top : (1 : A₃₁) ∈ _)
  rw [Ideal.map_map, hL, map_ρ₀_I₀, map_one, Ideal.mem_bot] at h1
  exact one_ne_zero h1

/-- The chart over `D(3)` is an open immersion, applied.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isOpenImmersion_three : IsOpenImmersion (reesBlowupAwayMap I₀ 3) :=
  isOpenImmersion_reesBlowupAwayMap I₀ 3

/-- The image of the chart over `D(X + 1)` is the preimage of `D(X + 1)`, applied.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem range_X_add_one :
    Set.range (reesBlowupAwayMap I₀ (X + 1)) =
      reesBlowup I₀ ⁻¹' (PrimeSpectrum.basicOpen (X + 1 : ℤ[X]) : Set (PrimeSpectrum ℤ[X])) :=
  range_reesBlowupAwayMap I₀ (X + 1)

/-- (the cover, in earnest): every point of `Bl_{V(2, X)}(Spec ℤ[X])` lies in the chart
over `D(3)`, over `D(X + 1)` or over `D(5)`: the open cover `reesBlowupOpenCover` of the family
`(3, X + 1, 5)` has these three charts and covers.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem mem_range_three_or (x : Proj I₀.reesGrading) :
    x ∈ Set.range (reesBlowupAwayMap I₀ 3) ∨ x ∈ Set.range (reesBlowupAwayMap I₀ (X + 1)) ∨
      x ∈ Set.range (reesBlowupAwayMap I₀ 5) := by
  have key : ∀ i : Fin 3, x ∈ Set.range (reesBlowupAwayMap I₀ (g₀ i)) →
      x ∈ Set.range (reesBlowupAwayMap I₀ 3) ∨ x ∈ Set.range (reesBlowupAwayMap I₀ (X + 1)) ∨
        x ∈ Set.range (reesBlowupAwayMap I₀ 5) := by
    intro i hi
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨i, y, hy⟩ := (reesBlowupOpenCover I₀ g₀ span_range_g₀).exists_eq x
  exact key i ⟨y, hy⟩

/-- (the glued scheme is the blow-up, applied): piece `1` of the gluing of the blow-ups
over `D(3)`, `D(X + 1)`, `D(5)`, followed by the isomorphism with `Bl_{V(2, X)}(Spec ℤ[X])`, is the
chart over `D(X + 1)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem ι_one_reesBlowupGluedIso_hom :
    (reesBlowupGlueData I₀ g₀ span_range_g₀).ι (1 : Fin 3) ≫
        (reesBlowupGluedIso I₀ g₀ span_range_g₀).hom =
      reesBlowupAwayMap I₀ (X + 1) :=
  ι_reesBlowupGluedIso_hom I₀ g₀ span_range_g₀ 1

/-- The glued scheme lies over `Spec ℤ[X]` as the blow-up does: piece `2`, mapped
to `Spec ℤ[X]`, is the blow-down to `Spec ℤ[X]_5` followed by `Spec ℤ[X]_5 → Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem ι_two_reesBlowupGluedIso_hom_reesBlowup :
    (reesBlowupGlueData I₀ g₀ span_range_g₀).ι (2 : Fin 3) ≫
        (reesBlowupGluedIso I₀ g₀ span_range_g₀).hom ≫ reesBlowup I₀ =
      reesBlowup _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] (Localization.Away (5 : ℤ[X])))) :=
  ι_reesBlowupGluedIso_hom_reesBlowup I₀ g₀ span_range_g₀ 2

/-- The transitions over `D(3(X + 1))` are inverse.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition_hom_hom_inst :
    (reesBlowupTransition I₀ 3 (X + 1)).hom ≫ (reesBlowupTransition I₀ (X + 1) 3).hom = 𝟙 _ :=
  reesBlowupTransition_hom_hom I₀ 3 (X + 1)

/-- The overlap of the charts over `D(3)` and `D(X + 1)` is the blow-up of
`Spec (ℤ[X]_3)_{X+1}`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_reesBlowupTransition_inst :
    IsPullback
      (reesBlowupAwayMap (I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X]))))
        (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])) (X + 1)))
      ((reesBlowupTransition I₀ 3 (X + 1)).hom ≫
        reesBlowupAwayMap (I₀.map (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X]))))
          (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3))
      (reesBlowupAwayMap I₀ 3) (reesBlowupAwayMap I₀ (X + 1)) :=
  isPullback_reesBlowupTransition I₀ 3 (X + 1)

/-- The exchange of the factors of the overlap over `D(15)` is `reesBlowupTransition I 3 5`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupOverlapIso_hom_pullbackSymmetry_inst :
    (reesBlowupOverlapIso I₀ 3 5).hom ≫ (pullbackSymmetry _ _).hom =
      (reesBlowupTransition I₀ 3 5).hom ≫ (reesBlowupOverlapIso I₀ 5 3).hom :=
  reesBlowupOverlapIso_hom_pullbackSymmetry I₀ 3 5

/-- The gluing datum read on the twofold blow-ups, applied:
for the pieces over `D(3)` and `D(X + 1)`, the inclusion `f 0 1` of the overlap is the restriction
map of the blow-up of `Spec (ℤ[X]_3)_{X+1}`, and the transition `t 0 1` is
`reesBlowupTransition I 3 (X + 1)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupOverlapIso_hom_t_inst :
    (reesBlowupOverlapIso I₀ 3 (X + 1)).hom ≫
        (reesBlowupGlueData I₀ g₀ span_range_g₀).f (0 : Fin 3) (1 : Fin 3) =
        reesBlowupAwayMap (I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X]))))
          (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])) (X + 1)) ∧
      (reesBlowupOverlapIso I₀ 3 (X + 1)).hom ≫
        (reesBlowupGlueData I₀ g₀ span_range_g₀).t (0 : Fin 3) (1 : Fin 3) =
        (reesBlowupTransition I₀ 3 (X + 1)).hom ≫ (reesBlowupOverlapIso I₀ (X + 1) 3).hom :=
  reesBlowupOverlapIso_hom_t I₀ g₀ span_range_g₀ 0 1

/-- A non-example of the hypothesis: the family `(2, X)` does not generate the unit ideal
of `ℤ[X]` (both vanish at the point `(2, X)`), so `D(2)`, `D(X)` do not cover `Spec ℤ[X]` and
give no open cover of the blow-up.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem span_range_two_X_ne_top : Ideal.span (Set.range ![(2 : ℤ[X]), X]) ≠ ⊤ := by
  have h : Set.range ![(2 : ℤ[X]), X] = {2, X} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [h]
  intro htop
  have h1 : I₀.map ρ₀ = ⊤ := by
    rw [show I₀ = ⊤ from htop, Ideal.map_top]
  rw [map_ρ₀_I₀] at h1
  exact bot_ne_top h1

/-- Lemma E.12.7 with the print's local conditions, applied: for `W = Spec ℤ[X]` and the
map `W → Spec ℤ[X]` given on global sections by `X ↦ 2X`, the conditions hold on every affine open
`U` of `W` (`2` is a non-zero-divisor of `O_W(U)`: `O_W(U)` is a domain into which `Γ(W, O_W)`
injects when `U ≠ ∅`, and the zero ring when `U = ∅`; `(2, X)·O_W(U) ⊆ 2·O_W(U)` as `X ↦ 2X`), so
the map lifts, uniquely, through `Spec ℤ[X][X/2] → Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_comp_affineBlowup_of_affineOpens_inst :
    ∃! ψ : Spec (CommRingCat.of ℤ[X]) ⟶ Spec (CommRingCat.of (I₀.dilatation 2)),
      ψ ≫ affineBlowup I₀ 2 = (Spec (CommRingCat.of ℤ[X])).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (φ₀ : ℤ[X] →+* ℤ[X]) ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv) := by
  have hli : ∀ x, (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom x) = x := fun x => by simp
  have hne : ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom ((φ₀ : ℤ[X] →+* ℤ[X]) 2) :
      Γ(Spec (CommRingCat.of ℤ[X]), ⊤)) ≠ 0 := by
    intro h0
    have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).hom.hom h0
    rw [hli, map_zero, φ₀_two] at h
    exact two_ne_zero h
  have hglob : I₀.map ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom.comp
      (φ₀ : ℤ[X] →+* ℤ[X])) ≤ Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom
        ((φ₀ : ℤ[X] →+* ℤ[X]) 2)} := by
    rw [← Ideal.map_map]
    calc (I₀.map (φ₀ : ℤ[X] →+* ℤ[X])).map (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom
        ≤ (Ideal.span {(φ₀ : ℤ[X] →+* ℤ[X]) 2}).map
            (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom := Ideal.map_mono map_φ₀_le
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  refine existsUnique_comp_affineBlowup_of_affineOpens I₀ _ 2 _ (fun U => ?_) (fun U => ?_)
  · rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    by_cases hU : Nonempty (U : (Spec (CommRingCat.of ℤ[X])).Opens)
    · have hres : (Spec (CommRingCat.of ℤ[X])).presheaf.map
          (homOfLE (le_top : (U : (Spec (CommRingCat.of ℤ[X])).Opens) ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom ((φ₀ : ℤ[X] →+* ℤ[X]) 2)) ≠ 0 := by
        intro h0
        exact hne (map_injective_of_isIntegral _ _ (h0.trans (map_zero _).symm))
      exact (mul_eq_zero.1 hy).resolve_right hres
    · exact TopCat.Presheaf.section_ext (Spec (CommRingCat.of ℤ[X])).sheaf U y 0
        (fun x hx => absurd ⟨⟨x, hx⟩⟩ hU)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hglob (Ideal.mem_map_of_mem _ ha))
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨_, (map_mul _ c _).symm.trans (congrArg _ hc)⟩

/-- (the glued scheme does not depend on the cover, in earnest for `reesBlowupGluedIso`):
the isomorphism between the gluings over the covers `(3, X + 1, 5)` and `(3, 5)` of `Spec ℤ[X]`,
through `Bl_{V(2, X)}(Spec ℤ[X])`, sends the piece over `D(3)` of the one to the piece over `D(3)`
of the other.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem ι_zero_reesBlowupGluedIso_trans_symm :
    (reesBlowupGlueData I₀ g₀ span_range_g₀).ι (0 : Fin 3) ≫
        ((reesBlowupGluedIso I₀ g₀ span_range_g₀) ≪≫
          (reesBlowupGluedIso I₀ g₁ span_range_g₁).symm).hom =
      (reesBlowupGlueData I₀ g₁ span_range_g₁).ι (0 : Fin 2) := by
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ι_reesBlowupGluedIso_hom]
  exact (Iso.comp_inv_eq _).2 (ι_reesBlowupGluedIso_hom I₀ g₁ span_range_g₁ 0).symm

open PuncturedPlane in
/-- Lemma E.12.7 with the print's local conditions, at the punctured plane, a scheme not of
the form `Spec` on its face (that it is not affine is not proved here): for
the punctured plane `W = D(X) ∪ D(Y) ⊆ Spec ℤ[X][Y]` over `Spec ℤ[X]` by `X ↦ 2X`, the conditions
hold on every affine open of `W` (`W` is integral and `2 ≠ 0` in `Γ(W, O_W)`; `(2, X) ↦ (2, 2X)`),
so the map `W → Spec ℤ[X]` lifts, uniquely, through `Spec ℤ[X][X/2] → Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_comp_affineBlowup_puncturedPlane :
    ∃! ψ : U₂.toScheme ⟶ Spec (CommRingCat.of (I₀.dilatation 2)),
      ψ ≫ affineBlowup I₀ 2 = U₂.toScheme.toSpecΓ ≫ Spec.map φ₂ := by
  have hinj : Function.Injective (U₂.ι.appTop).hom := by
    rw [Scheme.Opens.ι_appTop]
    have : Nonempty (U₂.ι ''ᵁ ⊤) := by
      rw [Scheme.Opens.ι_image_top]
      infer_instance
    exact map_injective_of_isIntegral _ _
  have h2top : (2 : Γ(Spec (CommRingCat.of R₂), ⊤)) ≠ 0 := by
    intro h0
    have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of R₂)).hom.hom h0
    rw [map_ofNat, map_zero] at h
    exact two_ne_zero h
  have hne : φ₂.hom 2 ≠ 0 := by
    rw [map_ofNat]
    intro h0
    apply h2top
    apply hinj
    rw [map_ofNat, map_zero]
    exact h0
  have hglob : I₀.map φ₂.hom ≤ Ideal.span {φ₂.hom 2} := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (map_φ₀_le (Ideal.mem_map_of_mem _ ha))
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    refine ⟨(CommRingCat.ofHom (C : ℤ[X] →+* R₂) ≫ (Scheme.ΓSpecIso (CommRingCat.of R₂)).inv ≫
      U₂.ι.appTop).hom c, ?_⟩
    change _ * (CommRingCat.ofHom (C : ℤ[X] →+* R₂) ≫ (Scheme.ΓSpecIso (CommRingCat.of R₂)).inv ≫
        U₂.ι.appTop).hom ((φ₀ : ℤ[X] →+* ℤ[X]) 2) =
      (CommRingCat.ofHom (C : ℤ[X] →+* R₂) ≫ (Scheme.ΓSpecIso (CommRingCat.of R₂)).inv ≫
        U₂.ι.appTop).hom ((φ₀ : ℤ[X] →+* ℤ[X]) a)
    rw [← map_mul, hc]
  refine existsUnique_comp_affineBlowup_of_affineOpens I₀ _ 2 φ₂.hom (fun U => ?_) (fun U => ?_)
  · rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    by_cases hU : Nonempty (U : U₂.toScheme.Opens)
    · have hres : U₂.toScheme.presheaf.map
          (homOfLE (le_top : (U : U₂.toScheme.Opens) ≤ ⊤)).op (φ₂.hom 2) ≠ 0 := by
        intro h0
        exact hne (map_injective_of_isIntegral _ _ (h0.trans (map_zero _).symm))
      exact (mul_eq_zero.1 hy).resolve_right hres
    · exact TopCat.Presheaf.section_ext U₂.toScheme.sheaf U y 0
        (fun x hx => absurd ⟨⟨x, hx⟩⟩ hU)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hglob (Ideal.mem_map_of_mem _ ha))
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨_, (map_mul _ c _).symm.trans (congrArg _ hc)⟩

end AlgebraicGeometry.BlowupGlueSanity
