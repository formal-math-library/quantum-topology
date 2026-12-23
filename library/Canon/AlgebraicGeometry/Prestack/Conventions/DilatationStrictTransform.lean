import Canon.AlgebraicGeometry.Prestack.Conventions.IdealSheafDilatation

universe u

open CategoryTheory Limits

namespace Ideal

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- **In `A[I/f]`, a cofactor of `f` over `I` is a unit**: if `g ∈ I` and `a·g = f`, then `a` is
invertible in the affine blow-up algebra, with inverse `g/f`. No regime on `f` is needed.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isUnit_algebraMap_dilatation_of_mul_eq {f g a : A} (hg : g ∈ I) (h : a * g = f) :
    IsUnit (algebraMap A (I.dilatation f) a) := by
  have hmem : algebraMap A (Localization.Away f) g *
      (IsLocalization.Away.invSelf f : Localization.Away f) ∈ I.dilatation f :=
    Algebra.subset_adjoin ⟨g, hg, rfl⟩
  refine IsUnit.of_mul_eq_one (⟨_, hmem⟩ : I.dilatation f) ?_
  apply Subtype.ext
  change algebraMap A (Localization.Away f) a *
    (algebraMap A (Localization.Away f) g * IsLocalization.Away.invSelf f) = 1
  rw [← mul_assoc, ← map_mul, h, IsLocalization.Away.mul_invSelf]

/-- **Blowing up a principal ideal along its own generator adds nothing**: for a non-zero-divisor
`g`, every element of `A[(g)/g]` comes from `A`, so an element of `A` that becomes a unit there is
already a unit of `A`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isUnit_of_isUnit_algebraMap_dilatation_self {g a : A} (hg : g ∈ nonZeroDivisors A)
    (h : IsUnit (algebraMap A ((Ideal.span {g}).dilatation g) a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have hbot : (Ideal.span {g}).dilatation g ≤ ⊥ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    refine Algebra.mem_bot.mpr ⟨c, ?_⟩
    change _ = algebraMap A (Localization.Away g) (c * g) * IsLocalization.Away.invSelf g
    rw [map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hbot u.2)
  refine IsUnit.of_mul_eq_one c ?_
  apply IsLocalization.injective (Localization.Away g) ((Submonoid.powers_le).mpr hg)
  have hu' := congrArg Subtype.val hu
  change algebraMap A (Localization.Away g) a * (u : Localization.Away g) = 1 at hu'
  rw [map_mul, hc, hu', map_one]

end Ideal

namespace AlgebraicGeometry

open Ideal Scheme.IdealSheafData

variable {Z : Scheme.{u}} {𝓔 𝓘 : Z.IdealSheafData}

/-- **If the affine blow-up filled the blow-up, the cofactor would be a unit on every chart.** Let
`Z` be affine, `𝓔(Z) = (f)`, `g ∈ 𝓘(Z)` and `f = a·g`. If `dilatationOpen` is all of `Bl_V(Z)`,
the chart `Spec A[I/g] ≅ D₊(g·X)` of the blow-up maps over `Z` into the affine blow-up
`Spec A[I/f]`, where `a` is a unit; so `a` is a unit in `A[I/g]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isUnit_algebraMap_of_dilatationOpen_eq_top (h : 𝓔 ≤ 𝓘)
    (hZ : IsAffineOpen (⊤ : Z.Opens)) {f g a : Γ(Z, ⊤)}
    (hf : 𝓔.ideal ⟨⊤, hZ⟩ = Ideal.span {f}) (hg : g ∈ 𝓘.ideal ⟨⊤, hZ⟩) (hfag : a * g = f)
    (htop : dilatationOpen 𝓔 𝓘 h = ⊤) :
    IsUnit (algebraMap Γ(Z, ⊤) ((𝓘.ideal ⟨⊤, hZ⟩).dilatation g) a) := by
  let cg : Spec (CommRingCat.of ((𝓘.ideal ⟨⊤, hZ⟩).dilatation g)) ⟶ idealSheafBlowup 𝓘 :=
    (dilatationChartIso hg).hom ≫
      (Proj.basicOpen (𝓘.ideal ⟨⊤, hZ⟩).reesGrading (reesElem hg)).ι ≫
        idealSheafBlowupι 𝓘 ⟨⊤, hZ⟩
  have hcg : cg ≫ idealSheafBlowupToBase 𝓘 =
      affineBlowup (𝓘.ideal ⟨⊤, hZ⟩) g ≫ hZ.fromSpec := by
    simp only [cg, Category.assoc]
    rw [idealSheafBlowupι_toBase, idealSheafBlowupPieceHom,
      ← dilatationChartIso_hom_ι_reesBlowup hg]
    simp only [Category.assoc]
  have hrange : Set.range cg ⊆ Set.range (dilatationOpen 𝓔 𝓘 h).ι := by
    rw [Scheme.Opens.range_ι, htop, TopologicalSpace.Opens.coe_top]
    exact Set.subset_univ _
  let l := IsOpenImmersion.lift (dilatationOpen 𝓔 𝓘 h).ι cg hrange
  have := isIso_idealSheafDilatationChart_top h hZ hf
  let φ := l ≫ inv (idealSheafDilatationChart h ⟨⊤, hZ⟩ hf)
  have hφ : φ ≫ affineBlowup (𝓘.ideal ⟨⊤, hZ⟩) f = affineBlowup (𝓘.ideal ⟨⊤, hZ⟩) g := by
    refine (cancel_mono hZ.fromSpec).mp ?_
    rw [Category.assoc, ← idealSheafDilatationChart_toBase h ⟨⊤, hZ⟩ hf, ← hcg]
    simp only [φ, Category.assoc, IsIso.inv_hom_id_assoc, idealSheafDilatationToBase]
    rw [← Category.assoc l, IsOpenImmersion.lift_fac]
  have hψ : CommRingCat.ofHom (algebraMap Γ(Z, ⊤) ((𝓘.ideal ⟨⊤, hZ⟩).dilatation f)) ≫
      Spec.preimage φ =
        CommRingCat.ofHom (algebraMap Γ(Z, ⊤) ((𝓘.ideal ⟨⊤, hZ⟩).dilatation g)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact hφ
  have e : (Spec.preimage φ).hom (algebraMap Γ(Z, ⊤) ((𝓘.ideal ⟨⊤, hZ⟩).dilatation f) a) =
      algebraMap Γ(Z, ⊤) ((𝓘.ideal ⟨⊤, hZ⟩).dilatation g) a :=
    congrArg (fun χ => χ.hom a) hψ
  rw [← e]
  exact (isUnit_algebraMap_dilatation_of_mul_eq hg hfag).map (Spec.preimage φ).hom

/-- **`Dil ≠ Bl`.** Let `Z` be affine, `𝓔(Z) = (f)`, `𝓘(Z) = (g)` with `g` a non-zero-divisor,
and `f = a·g` with `a` not a unit. Then the affine blow-up `dilatationOpen` is not all of the
blow-up `Bl_V(Z)`: its complement, the residual `Z̃_E`, is not empty.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationOpen_ne_top (h : 𝓔 ≤ 𝓘) (hZ : IsAffineOpen (⊤ : Z.Opens))
    {f g a : Γ(Z, ⊤)} (hf : 𝓔.ideal ⟨⊤, hZ⟩ = Ideal.span {f})
    (hI : 𝓘.ideal ⟨⊤, hZ⟩ = Ideal.span {g}) (hg : g ∈ nonZeroDivisors Γ(Z, ⊤))
    (hfag : a * g = f) (ha : ¬ IsUnit a) : dilatationOpen 𝓔 𝓘 h ≠ ⊤ := by
  intro htop
  have hg' : g ∈ 𝓘.ideal ⟨⊤, hZ⟩ := by
    rw [hI]
    exact Ideal.mem_span_singleton_self g
  have hu := isUnit_algebraMap_of_dilatationOpen_eq_top h hZ hf hg' hfag htop
  revert hu
  rw [hI]
  exact fun hu => ha (isUnit_of_isUnit_algebraMap_dilatation_self hg hu)

/-- **The closure reading of the strict transform is empty when `V` and `Z_E` have the same
points**: if `𝓘 ≤ √𝓔` (every point of `Z_E` lies on `V`), the closure in `Bl_V(Z)` of the
preimage of `Z_E − V` is empty; in that reading `Dil^E_V(Z)` would be all of `Bl_V(Z)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem closure_preimage_support_diff_eq_empty (hrad : 𝓘 ≤ 𝓔.radical) :
    closure (idealSheafBlowupToBase 𝓘 ⁻¹' ((𝓔.support : Set Z) \ 𝓘.support)) = ∅ := by
  have hsub : (𝓔.support : Set Z) ⊆ 𝓘.support := by
    have hle := support_antitone hrad
    rw [support_radical] at hle
    exact fun x hx => hle hx
  rw [Set.sdiff_eq_empty.mpr hsub, Set.preimage_empty, closure_empty]

/-- **The residual reading and the closure reading part.** Under the hypotheses of
`dilatationOpen_ne_top` and `𝓘 ≤ √𝓔`, the residual `Z̃_E` (`dilatationResidual`, whose
complement is `Spec A[I/f]` as the source's `Spec_Z` formula asks) is not the closure of the
preimage of `Z_E − V`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4–E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationResidual_ne_closure (h : 𝓔 ≤ 𝓘) (hZ : IsAffineOpen (⊤ : Z.Opens))
    {f g a : Γ(Z, ⊤)} (hf : 𝓔.ideal ⟨⊤, hZ⟩ = Ideal.span {f})
    (hI : 𝓘.ideal ⟨⊤, hZ⟩ = Ideal.span {g}) (hg : g ∈ nonZeroDivisors Γ(Z, ⊤))
    (hfag : a * g = f) (ha : ¬ IsUnit a) (hrad : 𝓘 ≤ 𝓔.radical) :
    dilatationResidual 𝓔 𝓘 h ≠
      closure (idealSheafBlowupToBase 𝓘 ⁻¹' ((𝓔.support : Set Z) \ 𝓘.support)) := by
  rw [closure_preimage_support_diff_eq_empty hrad]
  intro he
  apply dilatationOpen_ne_top h hZ hf hI hg hfag ha
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_top]
  exact Set.compl_empty_iff.mp he

section LemmaE127

variable {W : Scheme.{u}}

/-- **Lemma E.12.7 for the global affine blow-up, over one chart.** Let `U` be an affine open of
`Z` with `𝓔(U) = (f)`, and let `W` map to `U` through `φ : Γ(Z, U) → Γ(W, ⊤)`, with `W_E` cut by
the non-zero-divisor `φ f` (the global-sections form of `E`-regularity; not derived from the
source's) and `𝓘(U)·Γ(W, ⊤) ⊆ (φ f)` (the map sends `W_E` into `V`). Then the map `W → U ⊆ Z`
lifts uniquely through `Dil^E_V(Z) → Z`. The lift exists on the chart
`Spec Γ(Z, U)[𝓘(U)/f]`; it is unique because every lift lands in that chart, the piece
`Proj ⨁ₙ 𝓘(U)ⁿ` being `Bl_V(Z) ×_Z U` and its part in `Dil^E_V(Z)` being `D₊(f·X)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_lift_idealSheafDilatation (h : 𝓔 ≤ 𝓘) (U : Z.affineOpens) {f : Γ(Z, U)}
    (hf : 𝓔.ideal U = Ideal.span {f}) (φ : Γ(Z, U) →+* Γ(W, ⊤))
    (hφf : φ f ∈ nonZeroDivisors Γ(W, ⊤)) (hφI : (𝓘.ideal U).map φ ≤ Ideal.span {φ f}) :
    ∃! ψ : W ⟶ idealSheafDilatation 𝓔 𝓘 h,
      ψ ≫ idealSheafDilatationToBase 𝓔 𝓘 h =
        W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec := by
  obtain ⟨ψ₀, hψ₀, huniq⟩ := existsUnique_comp_affineBlowup_of_Γ (𝓘.ideal U) f W φ hφf hφI
  refine ⟨ψ₀ ≫ idealSheafDilatationChart h U hf, ?_, fun ψ hψ => ?_⟩
  · change (ψ₀ ≫ idealSheafDilatationChart h U hf) ≫ idealSheafDilatationToBase 𝓔 𝓘 h = _
    rw [Category.assoc, idealSheafDilatationChart_toBase, ← Category.assoc, hψ₀,
      Category.assoc]
  have hψ' : ψ ≫ idealSheafDilatationToBase 𝓔 𝓘 h =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec := hψ
  have hto : (dilatationOpen 𝓔 𝓘 h).ι ≫ idealSheafBlowupToBase 𝓘 =
      idealSheafDilatationToBase 𝓔 𝓘 h := rfl
  have hw : (W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ U.2.isoSpec.inv) ≫ (U : Z.Opens).ι =
      (ψ ≫ (dilatationOpen 𝓔 𝓘 h).ι) ≫ idealSheafBlowupToBase 𝓘 := by
    rw [Category.assoc ψ, hto, hψ']
    simp only [Category.assoc]
    exact congrArg (fun k => W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ k)
      (IsAffineOpen.isoSpec_inv_ι U.2)
  have hsq := isPullback_idealSheafBlowupι 𝓘 U
  let m := hsq.lift _ _ hw
  have hf' := mem_ideal_of_ideal_eq_span h hf
  have hrange : Set.range m ⊆
      Set.range (Proj.basicOpen (𝓘.ideal U).reesGrading (reesElem hf')).ι := by
    rw [Scheme.Opens.range_ι, ← preimage_idealSheafBlowupι_dilatationOpen h U hf]
    rintro _ ⟨w, rfl⟩
    change idealSheafBlowupι 𝓘 U (m w) ∈ dilatationOpen 𝓔 𝓘 h
    rw [← Scheme.Hom.comp_apply, hsq.lift_snd, Scheme.Hom.comp_apply]
    exact (ψ w).2
  let m' := IsOpenImmersion.lift (Proj.basicOpen (𝓘.ideal U).reesGrading (reesElem hf')).ι m
    hrange
  have hm' : m' ≫ (Proj.basicOpen (𝓘.ideal U).reesGrading (reesElem hf')).ι = m :=
    IsOpenImmersion.lift_fac _ _ _
  have hm'' : (m' ≫ (dilatationChartIso hf').inv) ≫ affineBlowup (𝓘.ideal U) f =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← dilatationChartIso_hom_ι_reesBlowup hf']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc m', hm']
    rw [← cancel_mono U.2.isoSpec.inv]
    simpa only [Category.assoc] using hsq.lift_fst _ _ hw
  have e := huniq _ hm''
  rw [← e, ← cancel_mono (dilatationOpen 𝓔 𝓘 h).ι]
  simp only [idealSheafDilatationChart, Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι,
    Scheme.isoOfEq_hom_ι_assoc]
  rw [← Category.assoc m', hm', hsq.lift_snd]

/-- **Lemma E.12.7 for the global affine blow-up, uniqueness.** Let `g : W → Z` and let `W` have
an open cover `𝒱` whose pieces map into affine opens `U i` of `Z` with `𝓔(U i) = (f i)`, through
`φ i : Γ(Z, U i) → Γ(𝒱ᵢ, ⊤)`, with `φ i (f i)` a non-zero-divisor (the same global form, on the
piece) and `𝓘(U i)·Γ(𝒱ᵢ, ⊤) ⊆ (φ i (f i))` (`g` sends `W_E` into `V` on the piece). Then two lifts
of `g` through `Dil^E_V(Z) → Z` are equal: they agree on every piece by
`existsUnique_lift_idealSheafDilatation`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem lift_idealSheafDilatation_ext (h : 𝓔 ≤ 𝓘) (𝒱 : W.OpenCover)
    (U : 𝒱.I₀ → Z.affineOpens) (f : ∀ i, Γ(Z, U i)) (hf : ∀ i, 𝓔.ideal (U i) = Ideal.span {f i})
    (φ : ∀ i, Γ(Z, U i) →+* Γ(𝒱.X i, ⊤))
    (hφf : ∀ i, φ i (f i) ∈ nonZeroDivisors Γ(𝒱.X i, ⊤))
    (hφI : ∀ i, (𝓘.ideal (U i)).map (φ i) ≤ Ideal.span {φ i (f i)}) (g : W ⟶ Z)
    (hg : ∀ i, 𝒱.f i ≫ g =
      (𝒱.X i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ (U i).2.fromSpec)
    {ψ₁ ψ₂ : W ⟶ idealSheafDilatation 𝓔 𝓘 h}
    (h₁ : ψ₁ ≫ idealSheafDilatationToBase 𝓔 𝓘 h = g)
    (h₂ : ψ₂ ≫ idealSheafDilatationToBase 𝓔 𝓘 h = g) : ψ₁ = ψ₂ := by
  refine 𝒱.hom_ext _ _ fun i => ?_
  obtain ⟨ψ, -, huniq⟩ :=
    existsUnique_lift_idealSheafDilatation h (U i) (hf i) (φ i) (hφf i) (hφI i)
  have e₁ : (𝒱.f i ≫ ψ₁) ≫ idealSheafDilatationToBase 𝓔 𝓘 h = 𝒱.f i ≫ g := by
    rw [Category.assoc, h₁]
  have e₂ : (𝒱.f i ≫ ψ₂) ≫ idealSheafDilatationToBase 𝓔 𝓘 h = 𝒱.f i ≫ g := by
    rw [Category.assoc, h₂]
  rw [huniq (𝒱.f i ≫ ψ₁) (e₁.trans (hg i)), huniq (𝒱.f i ≫ ψ₂) (e₂.trans (hg i))]

/-- **Lemma E.12.7 for the global affine blow-up, under a chart-wise hypothesis.** Let `g : W → Z`
satisfy the hypothesis `H`: on every open subscheme `T` of `W` (every open immersion `e : T → W`),
each point has an open neighbourhood `V` mapping into an affine open `U` of `Z` with
`𝓔(U) = (f)`, through `φ : Γ(Z, U) → Γ(V, ⊤)` with `φ f` a non-zero-divisor and
`𝓘(U)·Γ(V, ⊤) ⊆ (φ f)`. Then `g` lifts uniquely through `Dil^E_V(Z) → Z`: the lifts on the pieces
(`existsUnique_lift_idealSheafDilatation`) agree on overlaps and glue.
`H` is a condition on `W` and `g`, stated in charts; the source's conditions are that `W` is
`E`-regular and that `g(W_E) ⊆ V` (the source's map `f` is this file's `g`; `V` here is the
centre, not the neighbourhood of `H`). That these give `H` is not proved here and is left open;
the theorem is applied only where `H` is checked directly.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394 (the lifting property of the affine blow-up for `E`-regular
`W` with `g(W_E) ⊆ V`).
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_lift_idealSheafDilatation_of_local (h : 𝓔 ≤ 𝓘) (g : W ⟶ Z)
    (H : ∀ (T : Scheme.{u}) (e : T ⟶ W) [IsOpenImmersion e] (x : T),
      ∃ (V : T.Opens) (U : Z.affineOpens) (f : Γ(Z, U)) (_ : 𝓔.ideal U = Ideal.span {f})
        (φ : Γ(Z, U) →+* Γ(V.toScheme, ⊤)), x ∈ V ∧
          φ f ∈ nonZeroDivisors Γ(V.toScheme, ⊤) ∧ (𝓘.ideal U).map φ ≤ Ideal.span {φ f} ∧
            V.ι ≫ e ≫ g =
              V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec) :
    ∃! ψ : W ⟶ idealSheafDilatation 𝓔 𝓘 h, ψ ≫ idealSheafDilatationToBase 𝓔 𝓘 h = g := by
  have uniq : ∀ (T : Scheme.{u}) (e : T ⟶ W) [IsOpenImmersion e]
      (ψ₁ ψ₂ : T ⟶ idealSheafDilatation 𝓔 𝓘 h),
      ψ₁ ≫ idealSheafDilatationToBase 𝓔 𝓘 h = e ≫ g →
        ψ₂ ≫ idealSheafDilatationToBase 𝓔 𝓘 h = e ≫ g → ψ₁ = ψ₂ := by
    intro T e _ ψ₁ ψ₂ h₁ h₂
    refine Scheme.hom_ext_of_forall ψ₁ ψ₂ fun x => ?_
    obtain ⟨V, U, f, hf, φ, hx, hφf, hφI, hV⟩ := H T e x
    refine ⟨V, hx, ?_⟩
    obtain ⟨ψ, -, huniq⟩ := existsUnique_lift_idealSheafDilatation h U hf φ hφf hφI
    have e₁ : (V.ι ≫ ψ₁) ≫ idealSheafDilatationToBase 𝓔 𝓘 h = V.ι ≫ e ≫ g := by
      rw [Category.assoc, h₁]
    have e₂ : (V.ι ≫ ψ₂) ≫ idealSheafDilatationToBase 𝓔 𝓘 h = V.ι ≫ e ≫ g := by
      rw [Category.assoc, h₂]
    rw [huniq _ (e₁.trans hV), huniq _ (e₂.trans hV)]
  choose V U f hf φ hx hφf hφI hV using H W (𝟙 W)
  let 𝒱 : W.OpenCover := Scheme.Cover.mkOfCovers W (fun x => (V x).toScheme) (fun x => (V x).ι)
    (fun x => ⟨x, ⟨x, hx x⟩, rfl⟩)
  have hlift := fun x : W =>
    (existsUnique_lift_idealSheafDilatation h (U x) (hf x) (φ x) (hφf x) (hφI x)).exists
  choose ψ hψ using hlift
  have hψ' : ∀ x, ψ x ≫ idealSheafDilatationToBase 𝓔 𝓘 h = (V x).ι ≫ g := fun x =>
    (hψ x).trans ((hV x).symm.trans (congrArg (fun k => (V x).ι ≫ k) (Category.id_comp g)))
  have hcompat : ∀ x y,
      pullback.fst (𝒱.f x) (𝒱.f y) ≫ ψ x = pullback.snd (𝒱.f x) (𝒱.f y) ≫ ψ y := by
    intro x y
    refine uniq _ (pullback.fst (𝒱.f x) (𝒱.f y) ≫ 𝒱.f x) _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans
        (congrArg (pullback.fst (𝒱.f x) (𝒱.f y) ≫ ·) (hψ' x))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (pullback.snd (𝒱.f x) (𝒱.f y) ≫ ·) (hψ' y)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ g) (pullback.condition (f := 𝒱.f x) (g := 𝒱.f y)).symm).trans
              (Category.assoc _ _ _))))
  have hglue : 𝒱.glueMorphisms ψ hcompat ≫ idealSheafDilatationToBase 𝓔 𝓘 h = g :=
    𝒱.hom_ext _ _ fun x =>
      (Scheme.Cover.ι_glueMorphisms_assoc 𝒱 ψ hcompat x _).trans (hψ' x)
  refine ⟨𝒱.glueMorphisms ψ hcompat, hglue, fun χ hχ => ?_⟩
  exact uniq W (𝟙 W) _ _ (hχ.trans (Category.id_comp g).symm)
    (hglue.trans (Category.id_comp g).symm)

end LemmaE127

end AlgebraicGeometry
