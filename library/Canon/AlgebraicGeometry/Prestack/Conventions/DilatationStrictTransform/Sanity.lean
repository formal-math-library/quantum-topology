import Canon.AlgebraicGeometry.Prestack.Conventions.DilatationStrictTransform
import Canon.Models.IntTwoFour
import Canon.Models.TwoXLift
import Canon.Models.IntPolyCover
import Canon.Models.IntInvThree

namespace AlgebraicGeometry.StrictTransformSanity

open CategoryTheory IntTwoFour Ideal Scheme.IdealSheafData

/-- `E`-regularity at an instance (the source's base is not bound here): over
`S = Spec ℤ` itself, `Z = S` is `E`-regular for `E = V(4)`: `Z_E = V(4)` is cut on `Spec ℤ` by
the non-zero-divisor `4`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the definition of `E`-regularity).
Catalogue: rt-def-affine-blow-up. -/
theorem row1_isRegularAlong : Scheme.Hom.IsRegularAlong (𝟙 Z₀) 𝓔₀ :=
  (isRegularAlong_id_iff 𝓔₀).mpr fun x =>
    ⟨U₀, 4, show x ∈ (⊤ : Z₀.Opens) from trivial, four_mem_nonZeroDivisors_top, 𝓔₀_ideal U₀⟩

/-- (application, a value computed): in `ℤ[(2)/4]` the integer `2` is a unit (its inverse
is `2/4`): the source's construction makes `2` invertible here.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row2_isUnit_two_dilatation_four :
    IsUnit (algebraMap ℤ ((Ideal.span {(2 : ℤ)}).dilatation 4) 2) :=
  isUnit_algebraMap_dilatation_of_mul_eq (Ideal.mem_span_singleton_self 2) (by norm_num)

/-- (application; non-example): in `ℤ[(2)/2]` the integer `2` is not a unit; there `2` is the
generator, not a cofactor (the cofactor is `1`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row3_not_isUnit_two_dilatation_two :
    ¬ IsUnit (algebraMap ℤ ((Ideal.span {(2 : ℤ)}).dilatation 2) 2) := by
  intro h
  have h' := isUnit_of_isUnit_algebraMap_dilatation_self
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0)) h
  rw [Int.isUnit_iff] at h'
  omega

/-- (the source's `Spec_Z` formula at the instance): the affine blow-up of `Spec ℤ` with
centre `V(2)` with respect to `V(4)` is `Spec ℤ[(2)/4]` (over the global sections of `Spec ℤ`),
and there `2` is a unit.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394 (the formula for the affine blow-up of an affine scheme as the
`Spec` of a dilatation).
Catalogue: rt-def-affine-blow-up. -/
theorem row4_dilatation_iso_and_unit :
    Nonempty (Spec (CommRingCat.of ((𝓘₀.ideal U₀).dilatation 4)) ≅
        idealSheafDilatation 𝓔₀ 𝓘₀ 𝓔₀_le_𝓘₀) ∧
      IsUnit (algebraMap Γ(Z₀, ⊤) ((𝓘₀.ideal U₀).dilatation 4) 2) := by
  refine ⟨⟨idealSheafDilatationIsoOfAffine 𝓔₀_le_𝓘₀ U₀.2 (𝓔₀_ideal U₀)⟩, ?_⟩
  refine isUnit_algebraMap_dilatation_of_mul_eq (g := 2) ?_ (by norm_num)
  rw [𝓘₀_ideal]
  exact Ideal.mem_span_singleton_self _

/-- (`Dil ≠ Bl`, application at a non-degenerate instance): the affine blow-up of `Spec ℤ`
with centre `V(2)` with respect to `V(4)` is not the whole blow-up `Bl_{V(2)}(Spec ℤ)`: the
residual `Z̃_E` is not empty.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the affine blow-up as an open part of the blow-up).
Catalogue: rt-def-affine-blow-up. -/
theorem row5_dilatationOpen_ne_top : dilatationOpen 𝓔₀ 𝓘₀ 𝓔₀_le_𝓘₀ ≠ ⊤ :=
  dilatationOpen_ne_top 𝓔₀_le_𝓘₀ U₀.2 (𝓔₀_ideal U₀) (𝓘₀_ideal U₀) two_mem_nonZeroDivisors_top
    (a := 2) (by norm_num) not_isUnit_two_top

/-- (the same, as a point): the residual `Z̃_E` of the instance holds a point of the
blow-up.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row5'_dilatationResidual_nonempty :
    (dilatationResidual 𝓔₀ 𝓘₀ 𝓔₀_le_𝓘₀).Nonempty := by
  rw [dilatationResidual, Set.nonempty_compl]
  intro h
  apply row5_dilatationOpen_ne_top
  exact TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_top.symm)

/-- The closure reading at the instance: the closure in `Bl_{V(2)}(Spec ℤ)` of the
preimage of `V(4) − V(2)` is empty; in that reading the affine blow-up would be the whole
blow-up.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the description of the residual `Z̃_E`).
Catalogue: rt-def-affine-blow-up. -/
theorem row6_closure_reading_empty :
    closure (idealSheafBlowupToBase 𝓘₀ ⁻¹' ((𝓔₀.support : Set Z₀) \ 𝓘₀.support)) = ∅ :=
  closure_preimage_support_diff_eq_empty 𝓘₀_le_radical

/-- The separating fact: at the instance the residual `Z̃_E` is not the closure reading
of the strict transform; the residual reading gives `Spec ℤ[(2)/4]` and the closure
reading gives the whole blow-up.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row7_residual_ne_closure :
    dilatationResidual 𝓔₀ 𝓘₀ 𝓔₀_le_𝓘₀ ≠
      closure (idealSheafBlowupToBase 𝓘₀ ⁻¹' ((𝓔₀.support : Set Z₀) \ 𝓘₀.support)) :=
  dilatationResidual_ne_closure 𝓔₀_le_𝓘₀ U₀.2 (𝓔₀_ideal U₀) (𝓘₀_ideal U₀)
    two_mem_nonZeroDivisors_top (a := 2) (by norm_num) not_isUnit_two_top 𝓘₀_le_radical

/-- Lemma E.12.7 over one chart, at a non-degenerate instance: over
`Z = Spec ℤ[X]` with `Z_E = V(2)` and centre `V = V((2, X))`, the map `W = Spec ℤ[X] → Z` given by
`X ↦ 2X` sends `W_E = V(2)` (not empty; `2` a non-zero-divisor, so `W` is `E`-regular) into `V`,
and lifts uniquely through the affine blow-up `Dil^E_V(Z) → Z`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row8_existsUnique_lift :
    ∃! ψ : IdealSheafModels.Z₁ ⟶
        idealSheafDilatation DilatationModels.𝓔₁ IdealSheafModels.𝓘₁ DilatationModels.𝓔₁_le_𝓘₁,
      ψ ≫ idealSheafDilatationToBase DilatationModels.𝓔₁ IdealSheafModels.𝓘₁
          DilatationModels.𝓔₁_le_𝓘₁ =
        IdealSheafModels.Z₁.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (R := Γ(IdealSheafModels.Z₁, ⊤))
          (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) ≫
          IdealSheafModels.U₁.2.fromSpec :=
  existsUnique_lift_idealSheafDilatation DilatationModels.𝓔₁_le_𝓘₁ IdealSheafModels.U₁
    (DilatationModels.𝓔₁_ideal IdealSheafModels.U₁) TwoXLift.φ₁ TwoXLift.hφ₁ TwoXLift.map_φ₁_le

/-- Lemma E.12.7, uniqueness through a cover, at the non-degenerate instance: two lifts through
`Dil^E_V(Z) → Z` of the map `X ↦ 2X` of `Spec ℤ[X]` are equal, through the cover of `Spec ℤ[X]`
by the two basic opens `D(3)` and `D(5)` (`1 = 2·3 − 5`); on each piece the chart data are the
restrictions of those at that instance.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row9_lift_ext {ψ₁ ψ₂ : IdealSheafModels.Z₁ ⟶
      idealSheafDilatation DilatationModels.𝓔₁ IdealSheafModels.𝓘₁ DilatationModels.𝓔₁_le_𝓘₁}
    (h₁ : ψ₁ ≫ idealSheafDilatationToBase DilatationModels.𝓔₁ IdealSheafModels.𝓘₁
        DilatationModels.𝓔₁_le_𝓘₁ = TwoXLift.g₁)
    (h₂ : ψ₂ ≫ idealSheafDilatationToBase DilatationModels.𝓔₁ IdealSheafModels.𝓘₁
        DilatationModels.𝓔₁_le_𝓘₁ = TwoXLift.g₁) :
    ψ₁ = ψ₂ := by
  let 𝒱 : IdealSheafModels.Z₁.OpenCover :=
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of (Polynomial ℤ))
      IntPolyCover.g₁ IntPolyCover.span_range_g₁).openCover
  refine lift_idealSheafDilatation_ext DilatationModels.𝓔₁_le_𝓘₁ 𝒱
    (fun _ => IdealSheafModels.U₁) (fun _ => 2) (fun _ => DilatationModels.𝓔₁_ideal _)
    (fun i => (𝒱.f i).appTop.hom.comp TwoXLift.φ₁) (fun i => ?_) (fun i => ?_) TwoXLift.g₁
    (fun i => ?_) h₁ h₂
  · rw [RingHom.comp_apply, map_ofNat, map_ofNat]
    exact TwoXLift.two_mem_nonZeroDivisors_of_isOpenImmersion (𝒱.f i)
  · rw [← Ideal.map_map]
    refine (Ideal.map_mono TwoXLift.map_φ₁_le).trans ?_
    rw [Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
    exact le_rfl
  · have hn := Scheme.toSpecΓ_naturality (𝒱.f i)
    have hc : Spec.map (𝒱.f i).appTop ≫ Spec.map (CommRingCat.ofHom
          (R := Γ(IdealSheafModels.Z₁, ⊤)) (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) =
        Spec.map (CommRingCat.ofHom ((𝒱.f i).appTop.hom.comp TwoXLift.φ₁)) := by
      rw [← Spec.map_comp]
      rfl
    calc 𝒱.f i ≫ TwoXLift.g₁
        = (𝒱.f i ≫ IdealSheafModels.Z₁.toSpecΓ) ≫ Spec.map (CommRingCat.ofHom
            (R := Γ(IdealSheafModels.Z₁, ⊤)) (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) ≫
              IdealSheafModels.U₁.2.fromSpec := by
          simp only [TwoXLift.g₁, Category.assoc]
      _ = ((𝒱.X i).toSpecΓ ≫ Spec.map (𝒱.f i).appTop) ≫ Spec.map (CommRingCat.ofHom
            (R := Γ(IdealSheafModels.Z₁, ⊤)) (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) ≫
              IdealSheafModels.U₁.2.fromSpec :=
          congrArg (· ≫ Spec.map (CommRingCat.ofHom (R := Γ(IdealSheafModels.Z₁, ⊤))
            (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) ≫ IdealSheafModels.U₁.2.fromSpec) hn
      _ = (𝒱.X i).toSpecΓ ≫ (Spec.map (𝒱.f i).appTop ≫ Spec.map (CommRingCat.ofHom
            (R := Γ(IdealSheafModels.Z₁, ⊤)) (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁)) ≫
              IdealSheafModels.U₁.2.fromSpec := by
          simp only [Category.assoc]
      _ = _ := congrArg (fun m => (𝒱.X i).toSpecΓ ≫ m ≫ IdealSheafModels.U₁.2.fromSpec) hc

/-- Lemma E.12.7 for the global affine blow-up, glued form, applied: the map `X ↦ 2X` of `Spec ℤ[X]` meets the local hypotheses on every open subscheme (on the
whole of it, through its global sections, where `2` stays a non-zero-divisor and `(2, X)` goes
into `(2)`), so it lifts uniquely through `Dil^E_V(Z) → Z`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem row10_existsUnique_lift_of_local :
    ∃! ψ : IdealSheafModels.Z₁ ⟶
        idealSheafDilatation DilatationModels.𝓔₁ IdealSheafModels.𝓘₁ DilatationModels.𝓔₁_le_𝓘₁,
      ψ ≫ idealSheafDilatationToBase DilatationModels.𝓔₁ IdealSheafModels.𝓘₁
          DilatationModels.𝓔₁_le_𝓘₁ = TwoXLift.g₁ := by
  refine existsUnique_lift_idealSheafDilatation_of_local DilatationModels.𝓔₁_le_𝓘₁ TwoXLift.g₁
    fun T e _ x => ?_
  let k : (⊤ : T.Opens).toScheme ⟶ IdealSheafModels.Z₁ := (⊤ : T.Opens).ι ≫ e
  refine ⟨⊤, IdealSheafModels.U₁, 2, DilatationModels.𝓔₁_ideal _,
    k.appTop.hom.comp TwoXLift.φ₁, trivial, ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, map_ofNat, map_ofNat]
    exact TwoXLift.two_mem_nonZeroDivisors_of_isOpenImmersion k
  · rw [← Ideal.map_map]
    refine (Ideal.map_mono TwoXLift.map_φ₁_le).trans ?_
    rw [Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
    exact le_rfl
  · have hn := Scheme.toSpecΓ_naturality k
    have hc : Spec.map k.appTop ≫ Spec.map (CommRingCat.ofHom (R := Γ(IdealSheafModels.Z₁, ⊤))
          (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) =
        Spec.map (CommRingCat.ofHom (k.appTop.hom.comp TwoXLift.φ₁)) := by
      rw [← Spec.map_comp]
      rfl
    calc (⊤ : T.Opens).ι ≫ e ≫ TwoXLift.g₁
        = (k ≫ IdealSheafModels.Z₁.toSpecΓ) ≫ Spec.map (CommRingCat.ofHom
            (R := Γ(IdealSheafModels.Z₁, ⊤)) (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) ≫
              IdealSheafModels.U₁.2.fromSpec := by
          simp only [k, TwoXLift.g₁, Category.assoc]
      _ = ((⊤ : T.Opens).toScheme.toSpecΓ ≫ Spec.map k.appTop) ≫ Spec.map (CommRingCat.ofHom
            (R := Γ(IdealSheafModels.Z₁, ⊤)) (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) ≫
              IdealSheafModels.U₁.2.fromSpec :=
          congrArg (· ≫ Spec.map (CommRingCat.ofHom (R := Γ(IdealSheafModels.Z₁, ⊤))
            (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁) ≫ IdealSheafModels.U₁.2.fromSpec) hn
      _ = (⊤ : T.Opens).toScheme.toSpecΓ ≫ (Spec.map k.appTop ≫ Spec.map (CommRingCat.ofHom
            (R := Γ(IdealSheafModels.Z₁, ⊤)) (S := Γ(IdealSheafModels.Z₁, ⊤)) TwoXLift.φ₁)) ≫
              IdealSheafModels.U₁.2.fromSpec := by
          simp only [Category.assoc]
      _ = _ := congrArg (fun m => (⊤ : T.Opens).toScheme.toSpecΓ ≫ m ≫
            IdealSheafModels.U₁.2.fromSpec) hc

/-- `E`-regularity over a base other than the identity: over `S = Spec ℤ` with
`E = V(4)`, the `S`-scheme `Z = Spec ℤ[1/3]` (through the open immersion `Spec ℤ[1/3] → Spec ℤ`)
is `E`-regular: the pullback `Z_E = Z ×_S E` of `V(4)` is cut on `Spec ℤ[1/3]` by the
non-zero-divisor `4`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the definition of `E`-regularity).
Catalogue: rt-def-affine-blow-up. -/
theorem row11_isRegularAlong_away_three : Scheme.Hom.IsRegularAlong IntInvThree.π₃ 𝓔₀ :=
  fun x => ⟨IntInvThree.U₃, 4, show x ∈ (⊤ : IntInvThree.Z₃.Opens) from trivial,
    IntInvThree.four_mem_nonZeroDivisors, IntInvThree.comap_𝓔₀_ideal⟩

end AlgebraicGeometry.StrictTransformSanity
