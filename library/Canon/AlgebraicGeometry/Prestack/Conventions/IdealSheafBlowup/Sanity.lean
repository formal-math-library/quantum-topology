import Canon.AlgebraicGeometry.Prestack.Conventions.IdealSheafBlowup
import Canon.Models.IdealSheafModels

namespace AlgebraicGeometry.BlowupLocalSanity

open CategoryTheory Limits Polynomial IntPolyTwoX IdealSheafModels Ideal

/-- Computed value: the Rees map of `X ↦ 2X` sends `X·T ∈ ⨁ₙ (2, X)ⁿ` to `2X·T`: the
coefficient is mapped, the degree is kept.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row1_reesMap_X :
    ((reesMap I₀ (φ₀ : ℤ[X] →+* ℤ[X]) (I₀.map (φ₀ : ℤ[X] →+* ℤ[X])) le_rfl
        ⟨monomial 1 X, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact X_mem_I₀)⟩ :
          reesAlgebra (I₀.map (φ₀ : ℤ[X] →+* ℤ[X]))) : ℤ[X][X]) = monomial 1 (2 * X) := by
  rw [coe_reesMap, map_monomial]
  simp

/-- (non-example of a mis-reading): the Rees map does not send `X·T` to `X·T` (a reading
that forgets the ring map on coefficients fails here).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row2_reesMap_X_ne :
    ((reesMap I₀ (φ₀ : ℤ[X] →+* ℤ[X]) (I₀.map (φ₀ : ℤ[X] →+* ℤ[X])) le_rfl
        ⟨monomial 1 X, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact X_mem_I₀)⟩ :
          reesAlgebra (I₀.map (φ₀ : ℤ[X] →+* ℤ[X]))) : ℤ[X][X]) ≠ monomial 1 X := by
  rw [row1_reesMap_X]
  intro h
  have h' := congrArg (fun p : ℤ[X][X] => (p.coeff 1).coeff 1) h
  simp at h'

/-- (application): the blow-up map of `X ↦ 2X`,
`Bl_{V((2, 2X))}(Spec ℤ[X]) → Bl_{V((2, X))}(Spec ℤ[X])`, lies over `Spec` of `X ↦ 2X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row3_reesBlowupMap_reesBlowup :
    reesBlowupMap I₀ (φ₀ : ℤ[X] →+* ℤ[X]) _ rfl ≫ reesBlowup I₀ =
      reesBlowup (I₀.map (φ₀ : ℤ[X] →+* ℤ[X])) ≫
        Spec.map (CommRingCat.ofHom (φ₀ : ℤ[X] →+* ℤ[X])) :=
  reesBlowupMap_reesBlowup I₀ _ _ rfl

/-- (computed value): the Rees map of `X ↦ X + 1` sends `X·T ∈ ⨁ₙ (2, X)ⁿ` to `(X + 1)·T`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row4_reesMap_shift :
    ((reesMap I₀ (shift : ℤ[X] →+* ℤ[X]) (I₀.map (shift : ℤ[X] →+* ℤ[X])) le_rfl
        ⟨monomial 1 X, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact X_mem_I₀)⟩ :
          reesAlgebra (I₀.map (shift : ℤ[X] →+* ℤ[X]))) : ℤ[X][X]) = monomial 1 (X + 1) := by
  rw [coe_reesMap, map_monomial]
  simp [shift]

/-- Application: the automorphism `X ↦ X + 1` gives an isomorphism of blow-ups
`Bl_{V((2, X + 1))}(Spec ℤ[X]) ≅ Bl_{V((2, X))}(Spec ℤ[X])` over `Spec` of the automorphism; its
inverse followed by it is the identity (this holds of any isomorphism; that the inverse is the
blow-up map of the inverse automorphism is the definition of `reesBlowupIsoOfRingEquiv`, not stated
here).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row5_reesBlowupIso_shift :
    (reesBlowupIsoOfRingEquiv I₀ shift _ rfl).hom ≫ reesBlowup I₀ =
        reesBlowup (I₀.map (shift : ℤ[X] →+* ℤ[X])) ≫
          Spec.map (CommRingCat.ofHom (shift : ℤ[X] →+* ℤ[X])) ∧
      (reesBlowupIsoOfRingEquiv I₀ shift _ rfl).inv ≫
          (reesBlowupIsoOfRingEquiv I₀ shift _ rfl).hom = 𝟙 _ :=
  ⟨reesBlowupMap_reesBlowup I₀ _ _ rfl, Iso.inv_hom_id _⟩

/-- At a localisation not of the form `Localization.Away`: the blow-up of the
basic open `D(X + 1) ⊆ Spec ℤ[X]` along `V((2, X))` is the restriction of the blow-up of
`Spec ℤ[X]`; the ring `Γ(Spec ℤ[X], D(X + 1))` is a localisation away from `X + 1` by a Mathlib
instance for affine schemes.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row6_isPullback_basicOpen :
    IsPullback
      (reesBlowupMap I₁ (algebraMap Γ(Z₁, ⊤) Γ(Z₁, Z₁.basicOpen s₁)) _ rfl)
      (reesBlowup (I₁.map (algebraMap Γ(Z₁, ⊤) Γ(Z₁, Z₁.basicOpen s₁)))) (reesBlowup I₁)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Z₁, ⊤) Γ(Z₁, Z₁.basicOpen s₁)))) :=
  isPullback_reesBlowupMap_of_isLocalizationAway I₁ s₁ _ rfl

/-- The piece over `D(X + 1)` is the restriction of the piece over
`Spec ℤ[X]`, through the restriction map of pieces.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row7_isPullback_piece :
    IsPullback (idealSheafBlowupRes 𝓘₁ (Z₁.affineBasicOpen_le (V := U₁) s₁))
      (reesBlowup (𝓘₁.ideal (Z₁.affineBasicOpen (U := U₁) s₁))) (reesBlowup (𝓘₁.ideal U₁))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Z₁, ⊤) Γ(Z₁, Z₁.basicOpen s₁)))) := by
  rw [idealSheafBlowupRes_basicOpen]
  exact isPullback_idealSheafBlowupRes_basicOpen 𝓘₁ U₁ s₁

/-- The piece over `D(X + 1)` maps into `Spec ℤ[X]` through the piece over
`Spec ℤ[X]`, and lies over `D(X + 1)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row8_piece_basicOpen :
    idealSheafBlowupRes 𝓘₁ (Z₁.affineBasicOpen_le (V := U₁) s₁) ≫
          idealSheafBlowupPieceHom 𝓘₁ U₁ =
        idealSheafBlowupPieceHom 𝓘₁ (Z₁.affineBasicOpen (U := U₁) s₁) ∧
      Set.range (idealSheafBlowupPieceHom 𝓘₁ (Z₁.affineBasicOpen (U := U₁) s₁)) ⊆
        (Z₁.basicOpen s₁ : Set Z₁) :=
  ⟨idealSheafBlowupRes_pieceHom 𝓘₁ _, range_idealSheafBlowupPieceHom_subset 𝓘₁ _⟩

/-- The restriction maps of pieces compose along
`D((X + 1)·3) ⊆ D(X + 1) ⊆ Spec ℤ[X]`, and the restriction of a piece to itself is the identity.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row9_res_comp (hWV : W₁ ≤ V₁) (hVU : V₁ ≤ U₁) :
    idealSheafBlowupRes 𝓘₁ hWV ≫ idealSheafBlowupRes 𝓘₁ hVU =
        idealSheafBlowupRes 𝓘₁ (hWV.trans hVU) ∧
      idealSheafBlowupRes 𝓘₁ (le_refl U₁) = 𝟙 _ :=
  ⟨idealSheafBlowupRes_comp 𝓘₁ hVU hWV, idealSheafBlowupRes_self 𝓘₁ U₁⟩

/-- Composition of restriction maps at the inclusions themselves: `D((X + 1)·3) ⊆ D(X + 1) ⊆ Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row9'_res_comp :
    idealSheafBlowupRes 𝓘₁ (Z₁.affineBasicOpen_le t₁) ≫
        idealSheafBlowupRes 𝓘₁ (Z₁.affineBasicOpen_le (V := U₁) s₁) =
      idealSheafBlowupRes 𝓘₁
        ((Z₁.affineBasicOpen_le t₁).trans (Z₁.affineBasicOpen_le (V := U₁) s₁)) :=
  (row9_res_comp _ _).1

/-- Application: the glued blow-up of `Spec ℤ[X]` along the ideal sheaf of `(2, X)`,
restricted to the affine opens `Spec ℤ[X]` and `D(X + 1)`, is the blow-up `Proj ⨁ₙ 𝓘(U)ⁿ` of
each; the piece over `D(X + 1)` maps to `Spec ℤ[X]` through the glued scheme as it does alone.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row10_isPullback_glued :
    IsPullback (reesBlowup (𝓘₁.ideal U₁) ≫ U₁.2.isoSpec.inv) (idealSheafBlowupι 𝓘₁ U₁)
        (U₁ : Z₁.Opens).ι (idealSheafBlowupToBase 𝓘₁) ∧
      IsPullback (reesBlowup (𝓘₁.ideal V₁) ≫ V₁.2.isoSpec.inv) (idealSheafBlowupι 𝓘₁ V₁)
        (V₁ : Z₁.Opens).ι (idealSheafBlowupToBase 𝓘₁) ∧
      idealSheafBlowupι 𝓘₁ V₁ ≫ idealSheafBlowupToBase 𝓘₁ = idealSheafBlowupPieceHom 𝓘₁ V₁ :=
  ⟨isPullback_idealSheafBlowupι 𝓘₁ U₁, isPullback_idealSheafBlowupι 𝓘₁ V₁,
    idealSheafBlowupι_toBase 𝓘₁ V₁⟩

/-- Non-example of a mis-reading: there is no morphism from `Spec ℤ[X]` to `D(X + 1)` in
the index category (arrows go from a basic open to the open it is basic in, not back): the prime
`(X + 1)` lies in `Spec ℤ[X]` and not in `D(X + 1)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row11_not_hom : IsEmpty (@Quiver.Hom (BasicAffineOpens Z₁) _ U₁ V₁) := by
  refine ⟨fun h => ?_⟩
  have hle := BasicAffineOpens.le_of_hom h
  have hp : Prime (X + 1 : ℤ[X]) := by
    simpa [sub_eq_add_neg] using Polynomial.prime_X_sub_C (-1 : ℤ)
  let p : Z₁ := ⟨Ideal.span {X + 1}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩
  have hp1 : p ∈ ((U₁ : Z₁.affineOpens) : Z₁.Opens) := trivial
  have hp2 := hle hp1
  change p ∈ Z₁.basicOpen s₁ at hp2
  rw [basicOpen_eq_of_affine] at hp2
  exact hp2 (Ideal.mem_span_singleton_self _)

/-- Application at a scheme that is not affine: the blow-up of the punctured plane along
the point `X = 1`, `Y = 0`, restricted to the affine open `D(X)` of the plane, is the blow-up of
`D(X)` along the point, `Proj ⨁ₙ 𝓘(D(X))ⁿ`; and likewise over every affine open.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row12_isPullback_plane :
    IsPullback (reesBlowup (𝓘₂.ideal W₂) ≫ W₂.2.isoSpec.inv) (idealSheafBlowupι 𝓘₂ W₂)
        (W₂ : PuncturedPlane.U₂.toScheme.Opens).ι (idealSheafBlowupToBase 𝓘₂) ∧
      ∀ U : PuncturedPlane.U₂.toScheme.affineOpens,
        IsPullback (reesBlowup (𝓘₂.ideal U) ≫ U.2.isoSpec.inv) (idealSheafBlowupι 𝓘₂ U)
          (U : PuncturedPlane.U₂.toScheme.Opens).ι (idealSheafBlowupToBase 𝓘₂) :=
  ⟨isPullback_idealSheafBlowupι 𝓘₂ W₂, isPullback_idealSheafBlowupι 𝓘₂⟩

/-- Application at a scheme that is not affine: the pieces of the blow-up of the
punctured plane along the point are local, every square over a basic-open inclusion of affine
opens being a pullback.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row13_equifibered_plane : (idealSheafBlowupNatTrans 𝓘₂).Equifibered :=
  idealSheafBlowupNatTrans_equifibered 𝓘₂

/-- (application): the blow-up maps compose along `X ↦ 2X` followed by `X ↦ X + 1`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row14_reesBlowupMap_comp :
    reesBlowupMap (I₀.map (φ₀ : ℤ[X] →+* ℤ[X])) (shift : ℤ[X] →+* ℤ[X]) _ rfl ≫
        reesBlowupMap I₀ (φ₀ : ℤ[X] →+* ℤ[X]) _ rfl =
      reesBlowupMap I₀ ((shift : ℤ[X] →+* ℤ[X]).comp (φ₀ : ℤ[X] →+* ℤ[X])) _
        (Ideal.map_map _ _).symm :=
  reesBlowupMap_comp I₀ _ _ _ rfl _ _ rfl rfl _

/-- (application): for the affine scheme `Spec ℤ[X]`, the glued blow-up along the ideal
sheaf of `(2, X)` is the blow-up `Proj ⨁ₙ (2, X)ⁿ` of the ring of global sections, over
`Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row15_glued_affine :
    IsIso (idealSheafBlowupι 𝓘₁ U₁) ∧
      (idealSheafBlowupIsoOfAffine 𝓘₁ U₁.2).hom ≫ idealSheafBlowupToBase 𝓘₁ =
        idealSheafBlowupPieceHom 𝓘₁ U₁ :=
  ⟨isIso_idealSheafBlowupι_top 𝓘₁ U₁.2, idealSheafBlowupIsoOfAffine_hom_toBase 𝓘₁ U₁.2⟩

end AlgebraicGeometry.BlowupLocalSanity
