import Canon.AlgebraicGeometry.Prestack.Conventions.BlowupCocycle
import Canon.Models.IntPolyTwoX

namespace AlgebraicGeometry.BlowupCocycleSanity

open CategoryTheory Polynomial IntPolyTwoX

/-- The instance is not degenerate: `I·((A_3)_{X+1})_5 ≠ (1)`: the centre `V(2, X)` meets
`D(3(X + 1)·5)`, as `ℤ[X] → ℤ/2`, `X ↦ 0`, kills `I` and inverts `3(X + 1)·5`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem map_I₀_ne_top_three :
    I₀.map (algebraMap ℤ[X] (Localization.Away (algebraMap ℤ[X] A₃₁ 5)) :
      ℤ[X] →+* Localization.Away (algebraMap ℤ[X] A₃₁ 5)) ≠ ⊤ := by
  have h15 : ρ₀ (3 * (X + 1) * 5) = 1 := by
    simp [ρ₀]
    decide
  have hu : IsUnit (ρ₀ (3 * (X + 1) * 5)) := h15 ▸ isUnit_one
  let L : Localization.Away (algebraMap ℤ[X] A₃₁ 5) →+* ZMod 2 :=
    IsLocalization.Away.lift (S := Localization.Away (algebraMap ℤ[X] A₃₁ 5)) (3 * (X + 1) * 5) hu
  have hL : L.comp (algebraMap ℤ[X] (Localization.Away (algebraMap ℤ[X] A₃₁ 5))) = ρ₀ :=
    IsLocalization.Away.lift_comp (3 * (X + 1) * 5) hu
  intro htop
  have h1 := Ideal.mem_map_of_mem L
    (htop ▸ Submodule.mem_top : (1 : Localization.Away (algebraMap ℤ[X] A₃₁ 5)) ∈ _)
  rw [Ideal.map_map, hL, map_ρ₀_I₀, map_one, Ideal.mem_bot] at h1
  exact one_ne_zero h1

/-- (the threefold square, applied): the blow-up of `Spec ((ℤ[X]_3)_{X+1})_5` along
`V(2, X)` is the pullback of `Bl_{V(2, X)}(Spec ℤ[X])` along `Spec ((ℤ[X]_3)_{X+1})_5 → Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_three_X_add_one_five :
    IsPullback (reesBlowupAwayMap₃ I₀ 3 (X + 1) 5) (reesBlowup _) (reesBlowup I₀)
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℤ[X] (Localization.Away (algebraMap ℤ[X] A₃₁ 5))))) :=
  isPullback_reesBlowupAwayMap₃ I₀ 3 (X + 1) 5

/-- (the square of another ordering over the common base, applied): the blow-up over
`D((X + 1)·5·3)`, restricted in the order `X + 1`, `5`, `3`, is also the pullback of
`Bl_{V(2, X)}(Spec ℤ[X])` along `Spec ((ℤ[X]_3)_{X+1})_5 → Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_X_add_one_five_three :
    IsPullback (reesBlowupAwayMap₃ I₀ (X + 1) 5 3)
      (reesBlowup _ ≫ Spec.map (CommRingCat.ofHom
        (awayAwayAwayAlgEquiv (3 : ℤ[X]) (X + 1) 5 (X + 1) 5 3 (by ring)).toRingEquiv.toRingHom))
      (reesBlowup I₀) (Spec.map (CommRingCat.ofHom
        (algebraMap ℤ[X] (Localization.Away (algebraMap ℤ[X] A₃₁ 5))))) :=
  isPullback_reesBlowupAwayMap₃_of_eq I₀ 3 (X + 1) 5 (X + 1) 5 3 (by ring)

/-- The transition over `D(15(X + 1))` commutes with the maps to `Bl_{V(2, X)}`, applied.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_hom_comp_inst :
    (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 (X + 1) 5 5 3 (X + 1) rfl (by ring)).hom ≫
        reesBlowupAwayMap₃ I₀ 5 3 (X + 1) =
      reesBlowupAwayMap₃ I₀ 3 (X + 1) 5 :=
  reesBlowupTransition₃_hom_comp I₀ 3 (X + 1) 5 3 (X + 1) 5 5 3 (X + 1) rfl (by ring)

/-- The transition lies over `Spec ((ℤ[X]_3)_{X+1})_5`, applied.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_hom_reesBlowup_inst :
    (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 (X + 1) 5 (X + 1) 5 3 rfl (by ring)).hom ≫
        (reesBlowup _ ≫ Spec.map (CommRingCat.ofHom
          (R := Localization.Away (algebraMap ℤ[X] A₃₁ 5))
          (awayAwayAwayAlgEquiv (3 : ℤ[X]) (X + 1) 5 (X + 1) 5 3
            (by ring)).toRingEquiv.toRingHom)) =
      reesBlowup _ ≫ Spec.map (CommRingCat.ofHom
        (R := Localization.Away (algebraMap ℤ[X] A₃₁ 5))
        (awayAwayAwayAlgEquiv (3 : ℤ[X]) (X + 1) 5 3 (X + 1) 5 rfl).toRingEquiv.toRingHom) :=
  reesBlowupTransition₃_hom_reesBlowup I₀ 3 (X + 1) 5 3 (X + 1) 5 (X + 1) 5 3 rfl (by ring)

/-- Transitions compose, applied: the composite of the transitions
`(3, X + 1, 5) → (X + 1, 3, 5) → (5, X + 1, 3)` equals the direct transition
`(3, X + 1, 5) → (5, X + 1, 3)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_trans_inst :
    (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 (X + 1) 5 (X + 1) 3 5 rfl (by ring)).hom ≫
        (reesBlowupTransition₃ I₀ 3 (X + 1) 5 (X + 1) 3 5 5 (X + 1) 3
          (by ring) (by ring)).hom =
      (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 (X + 1) 5 5 (X + 1) 3 rfl (by ring)).hom :=
  reesBlowupTransition₃_trans I₀ 3 (X + 1) 5 3 (X + 1) 5 (X + 1) 3 5 5 (X + 1) 3 rfl
    (by ring) (by ring)

/-- The link with the twofold transition: over `D(15(X + 1))`, the transition
`(3, X + 1, 5) → (X + 1, 3, 5)` is the restriction to `D(5)` of `reesBlowupTransition I 3 (X + 1)`
over `D(3(X + 1))`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_hom_reesBlowupAwayMap_inst :
    (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 (X + 1) 5 (X + 1) 3 5 rfl (by ring)).hom ≫
        reesBlowupAwayMap ((I₀.map (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])))).map
          (algebraMap (Localization.Away (X + 1 : ℤ[X]))
            (Localization.Away (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3))))
          (algebraMap ℤ[X] (Localization.Away
            (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3)) 5) =
      reesBlowupAwayMap ((I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])))).map
          (algebraMap (Localization.Away (3 : ℤ[X])) A₃₁)) (algebraMap ℤ[X] A₃₁ 5) ≫
        (reesBlowupTransition I₀ 3 (X + 1)).hom :=
  reesBlowupTransition₃_hom_reesBlowupAwayMap I₀ 3 (X + 1) 5 3 (X + 1) 5 rfl (by ring)

/-- The cocycle condition over `D(15(X + 1))`: around the loop of the six
orderings of `(3, X + 1, 5)` the transitions compose to the identity.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_cocycle_inst :
    (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 (X + 1) 5 (X + 1) 3 5 rfl (by ring)).hom ≫
      (reesBlowupTransition₃ I₀ 3 (X + 1) 5 (X + 1) 3 5 (X + 1) 5 3 (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I₀ 3 (X + 1) 5 (X + 1) 5 3 5 (X + 1) 3 (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I₀ 3 (X + 1) 5 5 (X + 1) 3 5 3 (X + 1) (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I₀ 3 (X + 1) 5 5 3 (X + 1) 3 5 (X + 1) (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 5 (X + 1) 3 (X + 1) 5 (by ring) rfl).hom =
        𝟙 _ :=
  reesBlowupTransition₃_cocycle I₀ 3 (X + 1) 5

/-- The transition of an ordering to itself is the identity, at `(3, X + 1, 5)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_self_inst :
    (reesBlowupTransition₃ I₀ 3 (X + 1) 5 3 (X + 1) 5 3 (X + 1) 5 rfl rfl).hom = 𝟙 _ :=
  reesBlowupTransition₃_self I₀ 3 (X + 1) 5 3 (X + 1) 5 rfl

/-- Lemma E.12.7 through global sections, applied: for `W = Spec ℤ[X]` and the map
`W → Spec ℤ[X]` given on global sections by `X ↦ 2X`, the image of `2` is a non-zero-divisor of
`Γ(W, O_W)` and `(2, X)·Γ(W, O_W) ⊆ 2·Γ(W, O_W)`, so the map lifts, uniquely, through
`Spec ℤ[X][X/2] → Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_comp_affineBlowup_of_Γ_inst :
    ∃! ψ : Spec (CommRingCat.of ℤ[X]) ⟶ Spec (CommRingCat.of (I₀.dilatation 2)),
      ψ ≫ affineBlowup I₀ 2 = (Spec (CommRingCat.of ℤ[X])).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (φ₀ : ℤ[X] →+* ℤ[X]) ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv) := by
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).hom.hom :=
    Function.LeftInverse.injective (g := (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom)
      (fun x => by simp)
  refine existsUnique_comp_affineBlowup_of_Γ I₀ 2 _ _ ?_ ?_
  · refine mem_nonZeroDivisors_of_injective hinj ?_
    change (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom ((φ₀ : ℤ[X] →+* ℤ[X]) 2)) ∈ _
    simpa using hφ₀
  · change I₀.map ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom.comp
      (φ₀ : ℤ[X] →+* ℤ[X])) ≤ Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom
        ((φ₀ : ℤ[X] →+* ℤ[X]) 2)}
    rw [← Ideal.map_map]
    calc (I₀.map (φ₀ : ℤ[X] →+* ℤ[X])).map (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom
        ≤ (Ideal.span {(φ₀ : ℤ[X] →+* ℤ[X]) 2}).map
            (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom := Ideal.map_mono map_φ₀_le
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]

end AlgebraicGeometry.BlowupCocycleSanity
