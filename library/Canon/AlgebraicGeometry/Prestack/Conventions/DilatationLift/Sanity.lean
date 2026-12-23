import Canon.AlgebraicGeometry.Prestack.Conventions.DilatationLift
import Canon.Models.IntPolyTwoX

namespace AlgebraicGeometry.DilatationLiftSanity

open CategoryTheory Polynomial IntPolyTwoX

/-- The blow-up is `E`-regular: `2` is a non-zero-divisor of `ℤ[X][X/2]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem two_mem_nonZeroDivisors_dilatation :
    algebraMap ℤ[X] (I₀.dilatation 2) 2 ∈ nonZeroDivisors (I₀.dilatation 2) :=
  I₀.algebraMap_mem_nonZeroDivisors_dilatation 2

/-- (the generator): `2 · (X/2) = X` in `ℤ[X][X/2]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem two_mul_gen_X :
    algebraMap ℤ[X] (I₀.dilatation 2) 2 * I₀.dilatationGen 2 X X_mem_I₀ =
      algebraMap ℤ[X] (I₀.dilatation 2) X :=
  I₀.algebraMap_mul_dilatationGen 2 X X_mem_I₀

/-- (the lift, computed): the lift of `X ↦ 2X` to `ℤ[X][X/2] → ℤ[X]` sends `X/2` to `X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationLift_gen_X :
    I₀.dilatationLift 2 (φ₀ : ℤ[X] →+* ℤ[X]) hφ₀ map_φ₀_le
      (I₀.dilatationGen 2 X X_mem_I₀) = X := by
  have h := I₀.mul_dilatationLift_dilatationGen 2 (φ₀ : ℤ[X] →+* ℤ[X])
    hφ₀ map_φ₀_le X X_mem_I₀
  simp only [RingHom.coe_coe, aeval_X, map_ofNat] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- (the lift restricts to `φ₀`): `ℤ[X] → ℤ[X][X/2] → ℤ[X]` sends `X` to `2X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationLift_algebraMap_X :
    I₀.dilatationLift 2 (φ₀ : ℤ[X] →+* ℤ[X]) hφ₀ map_φ₀_le
      (algebraMap ℤ[X] _ X) = 2 * X := by
  rw [← RingHom.comp_apply, Ideal.dilatationLift_comp_algebraMap]
  simp

/-- (uniqueness, applied): every ring map `ℤ[X][X/2] → ℤ[X]` that restricts to `X ↦ 2X`
sends `X/2` to `X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem ringHom_gen_X (ψ : I₀.dilatation 2 →+* ℤ[X])
    (hψ : ψ.comp (algebraMap ℤ[X] (I₀.dilatation 2)) = (φ₀ : ℤ[X] →+* ℤ[X])) :
    ψ (I₀.dilatationGen 2 X X_mem_I₀) = X := by
  have h2 : ψ (algebraMap ℤ[X] (I₀.dilatation 2) 2) ∈ nonZeroDivisors ℤ[X] := by
    rw [← RingHom.comp_apply, hψ]
    exact hφ₀
  rw [I₀.dilatation_ringHom_ext 2 h2
    (hψ.trans (I₀.dilatationLift_comp_algebraMap 2 _ hφ₀ map_φ₀_le).symm)]
  exact dilatationLift_gen_X

/-- (a non-example: the condition `I·B ≤ (f)` is not automatic): the identity of `ℤ[X]`,
under which `2` is a non-zero-divisor, does not factor through `ℤ[X] → ℤ[X][X/2]`, since
`X ∉ (2)`: `Spec ℤ[X] → Spec ℤ[X]` restricted to `V(2)` does not factor through `V(2, X)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_exists_ringHom_comp_eq_id :
    ¬ ∃ ψ : I₀.dilatation 2 →+* ℤ[X],
      ψ.comp (algebraMap ℤ[X] (I₀.dilatation 2)) = RingHom.id ℤ[X] := by
  rintro ⟨ψ, hψ⟩
  have h := I₀.map_le_span_of_dilatation 2 ψ
  rw [hψ, Ideal.map_id, ← RingHom.comp_apply, hψ, RingHom.id_apply] at h
  exact X_not_mem_span_two (h X_mem_I₀)

/-- The absolute bijection, computed backwards: the inverse of the bijection of
Lemma E.12.7 sends `X ↦ 2X` to the map with `X/2 ↦ X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationHomEquiv_symm_gen_X :
    ((I₀.dilatationHomEquiv 2 ℤ[X]).symm
      ⟨(φ₀ : ℤ[X] →+* ℤ[X]), hφ₀, map_φ₀_le⟩).1
        (I₀.dilatationGen 2 X X_mem_I₀) = X :=
  dilatationLift_gen_X

/-- The absolute bijection, computed forwards: it sends the lift back to `X ↦ 2X`,
evaluated at `X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationHomEquiv_lift_X :
    (I₀.dilatationHomEquiv 2 ℤ[X]
      ⟨I₀.dilatationLift 2 (φ₀ : ℤ[X] →+* ℤ[X]) hφ₀ map_φ₀_le, by
          rw [← RingHom.comp_apply, Ideal.dilatationLift_comp_algebraMap]
          exact hφ₀⟩).1 X = 2 * X :=
  dilatationLift_algebraMap_X

/-- The relative lift over `S = Spec ℤ`, `E = V(2)`: the `ℤ`-algebra lift of
`X ↦ 2X` sends `X/2` to `X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationLiftAlgHom_gen_X :
    I₀.dilatationLiftAlgHom 2 two_nonZeroDivisors_rel φ₀ map_φ₀_le'
      (I₀.dilatationGen (algebraMap ℤ ℤ[X] 2) X X_mem_I₀) = X := by
  have h := I₀.mul_dilatationLift_dilatationGen (algebraMap ℤ ℤ[X] 2) (φ₀ : ℤ[X] →+* ℤ[X])
    (Ideal.algHom_algebraMap_mem_nonZeroDivisors 2 two_nonZeroDivisors_rel φ₀)
    (I₀.map_algHom_le_span 2 φ₀ map_φ₀_le') X X_mem_I₀
  simp only [RingHom.coe_coe, aeval_X, map_ofNat] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- The relative bijection of Lemma E.12.7, computed backwards: the inverse sends
`X ↦ 2X` to the `ℤ`-algebra map with `X/2 ↦ X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationAlgHomEquiv_symm_gen_X :
    (I₀.dilatationAlgHomEquiv 2 ℤ[X] two_nonZeroDivisors_rel).symm ⟨φ₀, map_φ₀_le'⟩
      (I₀.dilatationGen (algebraMap ℤ ℤ[X] 2) X X_mem_I₀) = X :=
  dilatationLiftAlgHom_gen_X

/-- The relative bijection, computed forwards: a `ℤ`-algebra map
`ψ : ℤ[X][X/2] → ℤ[X]` with `X/2 ↦ X` goes to `X ↦ 2X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationAlgHomEquiv_apply_X
    (ψ : I₀.dilatation (algebraMap ℤ ℤ[X] 2) →ₐ[ℤ] ℤ[X])
    (hψ : ψ (I₀.dilatationGen (algebraMap ℤ ℤ[X] 2) X X_mem_I₀) = X) :
    (I₀.dilatationAlgHomEquiv 2 ℤ[X] two_nonZeroDivisors_rel ψ).1 X = 2 * X := by
  change ψ (algebraMap ℤ[X] _ X) = 2 * X
  have h := congrArg ψ (I₀.algebraMap_mul_dilatationGen (algebraMap ℤ ℤ[X] 2) X X_mem_I₀)
  rw [map_mul, hψ, ← IsScalarTower.algebraMap_apply, AlgHom.commutes] at h
  simpa using h.symm

/-- Naturality in `W`, applied: composing with `X ↦ X + 1` after the lift agrees with
the bijection at `X ↦ 2X + 2`, evaluated at `X`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationAlgHomEquiv_comp_X :
    (I₀.dilatationAlgHomEquiv 2 ℤ[X] two_nonZeroDivisors_rel
      (χ₀.comp (I₀.dilatationLiftAlgHom 2 two_nonZeroDivisors_rel φ₀ map_φ₀_le'))).1 X =
        2 * X + 2 := by
  rw [I₀.dilatationAlgHomEquiv_comp 2 two_nonZeroDivisors_rel two_nonZeroDivisors_rel]
  change χ₀ ((I₀.dilatationLiftAlgHom 2 two_nonZeroDivisors_rel φ₀ map_φ₀_le').comp
    (IsScalarTower.toAlgHom ℤ ℤ[X] _) X) = _
  rw [Ideal.dilatationLiftAlgHom_comp]
  simp only [φ₀, χ₀, aeval_X, map_mul, map_ofNat]
  ring

/-- The print's `f(W_E) ⊆ V`, on spectra: the restriction of `Spec φ₀` to
`V(2) ⊆ Spec ℤ[X]` factors through `V(2, X)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_spec_factor_φ₀ :
    ∃ k : Spec (CommRingCat.of (ℤ[X] ⧸ Ideal.span {(φ₀ : ℤ[X] →+* ℤ[X]) 2})) ⟶
        Spec (CommRingCat.of (ℤ[X] ⧸ I₀)),
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(φ₀ : ℤ[X] →+* ℤ[X]) 2}))) ≫
          Spec.map (CommRingCat.ofHom (φ₀ : ℤ[X] →+* ℤ[X])) =
        k ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₀)) :=
  (exists_spec_factor_iff I₀ _ _).mpr map_φ₀_le

/-- (Lemma E.12.7 on spectra, applied): `Spec φ₀ : Spec ℤ[X] → Spec ℤ[X]` lifts uniquely
through the standing `affineBlowup (2, X) 2 : Spec ℤ[X][X/2] → Spec ℤ[X]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_lift_φ₀ :
    ∃! ψ : Spec (CommRingCat.of ℤ[X]) ⟶ Spec (CommRingCat.of (I₀.dilatation 2)),
      ψ ≫ affineBlowup I₀ 2 = Spec.map (CommRingCat.ofHom (φ₀ : ℤ[X] →+* ℤ[X])) :=
  existsUnique_comp_affineBlowup I₀ 2 _ hφ₀ exists_spec_factor_φ₀

/-- (a non-example on spectra): the identity of `Spec ℤ[X]` does not lift through
`affineBlowup (2, X) 2`; its restriction to `V(2)` does not factor through `V(2, X)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem not_exists_lift_id :
    ¬ ∃ ψ : Spec (CommRingCat.of ℤ[X]) ⟶ Spec (CommRingCat.of (I₀.dilatation 2)),
      ψ ≫ affineBlowup I₀ 2 = Spec.map (CommRingCat.ofHom (RingHom.id ℤ[X])) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective ψ
  change Spec.map ψ ≫ Spec.map _ = _ at hψ
  rw [← Spec.map_comp, Spec.map_inj] at hψ
  exact not_exists_ringHom_comp_eq_id ⟨ψ.hom, congrArg CommRingCat.Hom.hom hψ⟩

/-- (the other direction on spectra, applied): for the lift of `φ₀`, the restriction of
`Spec ℤ[X] → Spec ℤ[X][X/2] → Spec ℤ[X]` to the divisor cut out by the image of `2` factors
through `V(2, X)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_spec_factor_lift_φ₀ :
    ∃ k : Spec (CommRingCat.of (ℤ[X] ⧸ Ideal.span {(Spec.preimage (Spec.map (CommRingCat.ofHom
        (I₀.dilatationLift 2 (φ₀ : ℤ[X] →+* ℤ[X]) hφ₀ map_φ₀_le)))).hom
          (algebraMap ℤ[X] (I₀.dilatation 2) 2)})) ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ I₀)),
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(Spec.preimage (Spec.map
          (CommRingCat.ofHom (I₀.dilatationLift 2 (φ₀ : ℤ[X] →+* ℤ[X]) hφ₀ map_φ₀_le)))).hom
            (algebraMap ℤ[X] (I₀.dilatation 2) 2)}))) ≫
          (Spec.map (CommRingCat.ofHom (I₀.dilatationLift 2 (φ₀ : ℤ[X] →+* ℤ[X]) hφ₀ map_φ₀_le))
            ≫ affineBlowup I₀ 2) =
        k ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I₀)) :=
  exists_spec_factor_of_affineBlowup I₀ 2 _

/-- The blow-up over `D(3)` then `D(X + 1)` is the pullback to `D(3(X + 1))`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_three_X_add_one :
    IsPullback (reesBlowupAwayMap (I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X]))))
        (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])) (X + 1)) ≫ reesBlowupAwayMap I₀ 3)
      (reesBlowup ((I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])))).map
        (algebraMap (Localization.Away (3 : ℤ[X])) A₃₁)))
      (reesBlowup I₀) (Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] A₃₁))) :=
  isPullback_reesBlowupAwayMap_comp I₀ 3 (X + 1)

/-- (the exchanged square, applied): the blow-up over `D(X + 1)` then `D(3)` is also the
pullback to `D(3(X + 1))`, read through `(A_3)_{X+1} ≅ (A_{X+1})_3`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_X_add_one_three :
    IsPullback (reesBlowupAwayMap (I₀.map (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X]))))
        (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3) ≫ reesBlowupAwayMap I₀ (X + 1))
      (reesBlowup ((I₀.map (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])))).map
        (algebraMap (Localization.Away (X + 1 : ℤ[X]))
          (Localization.Away (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3)))) ≫
        Spec.map (CommRingCat.ofHom (awayAwayAlgEquiv (3 : ℤ[X]) (X + 1) : _ →+* _)))
      (reesBlowup I₀) (Spec.map (CommRingCat.ofHom (algebraMap ℤ[X] A₃₁))) :=
  isPullback_reesBlowupAwayMap_comp_swap I₀ 3 (X + 1)

/-- (the isomorphism `(A_3)_{X+1} ≅ (A_{X+1})_3`, applied): it sends `1/(X + 1)` to
`1/(X + 1)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem awayAwayAlgEquiv_three_X_add_one :
    awayAwayAlgEquiv (3 : ℤ[X]) (X + 1)
        (IsLocalization.Away.invSelf (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])) (X + 1))) =
      algebraMap (Localization.Away (X + 1 : ℤ[X]))
        (Localization.Away (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3))
        (IsLocalization.Away.invSelf (X + 1 : ℤ[X])) :=
  awayAwayAlgEquiv_invSelf 3 (X + 1)

/-- (the transition isomorphism, applied): on `D(3(X + 1))` the blow-ups over `D(3)` and
`D(X + 1)` are identified compatibly with their maps to `Bl_{V(2, X)}(Spec ℤ[X])` and over
`(A_3)_{X+1} ≅ (A_{X+1})_3`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition_three_X_add_one :
    (reesBlowupTransition I₀ 3 (X + 1)).hom ≫
        (reesBlowupAwayMap (I₀.map (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X]))))
          (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3) ≫
            reesBlowupAwayMap I₀ (X + 1)) =
      reesBlowupAwayMap (I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X]))))
        (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])) (X + 1)) ≫ reesBlowupAwayMap I₀ 3 ∧
    (reesBlowupTransition I₀ 3 (X + 1)).hom ≫
        (reesBlowup ((I₀.map (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])))).map
          (algebraMap (Localization.Away (X + 1 : ℤ[X]))
            (Localization.Away (algebraMap ℤ[X] (Localization.Away (X + 1 : ℤ[X])) 3)))) ≫
          Spec.map (CommRingCat.ofHom (awayAwayAlgEquiv (3 : ℤ[X]) (X + 1) : _ →+* _))) =
      reesBlowup ((I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])))).map
        (algebraMap (Localization.Away (3 : ℤ[X])) A₃₁)) :=
  ⟨reesBlowupTransition_hom_comp I₀ 3 (X + 1), reesBlowupTransition_hom_reesBlowup I₀ 3 (X + 1)⟩

/-- (the instance is not degenerate): `I·(A_3)_{X+1} ≠ (1)`: the centre `V(2, X)` meets
`D(3(X + 1))`, as `ℤ[X] → ℤ/2`, `X ↦ 0`, kills `I` and inverts `3(X + 1)`; so the blow-up of
`Spec (A_3)_{X+1}` considered here is along a non-empty centre.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem map_I₀_ne_top :
    (I₀.map (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])))).map
      (algebraMap (Localization.Away (3 : ℤ[X])) A₃₁) ≠ ⊤ := by
  have hu : IsUnit (ρ₀ (3 * (X + 1))) := ρ₀_three_mul ▸ isUnit_one
  let L : A₃₁ →+* ZMod 2 := IsLocalization.Away.lift (3 * (X + 1)) hu
  have hL : L.comp (algebraMap ℤ[X] A₃₁) = ρ₀ :=
    IsLocalization.Away.lift_comp (3 * (X + 1)) hu
  intro htop
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at htop
  have h1 := Ideal.mem_map_of_mem L (htop ▸ Submodule.mem_top : (1 : A₃₁) ∈ _)
  rw [Ideal.map_map, hL, map_ρ₀_I₀, map_one, Ideal.mem_bot] at h1
  exact one_ne_zero h1

end AlgebraicGeometry.DilatationLiftSanity
