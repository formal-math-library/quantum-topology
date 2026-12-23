import Canon.AlgebraicGeometry.DModule.Crystal.Support

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {sh : CommRingCat.UpperShriek.{u}}
  {k : CommRingCat.{u}} {π : X ⟶ Spec k}

/-- `Y = X`: the complement of `i = 𝟙 X` is empty, so every D-crystal is supported on `X`
(`M_D(X)_X = M_D(X)`).
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
theorem DCrystal.isSupportedOn_id (M : DCrystal sh X π) :
    DCrystal.isSupportedOn sh π (𝟙 X) M := by
  intro T
  have hq : Subsingleton (T.obj.ring ⧸ T.obj.ideal) := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum (T.obj.ring ⧸ T.obj.ideal)) := inferInstance
    exact (T.obj.toX p).2 ⟨(T.obj.toX p).1, by simp⟩
  have hI : T.obj.ideal = ⊤ := Ideal.Quotient.subsingleton_iff.mp hq
  obtain ⟨n, hn⟩ : IsNilpotent T.obj.ideal := T.property
  have h1 : (1 : T.obj.ring) ∈ (⊤ : Ideal T.obj.ring) := Submodule.mem_top
  rw [← Ideal.top_pow T.obj.ring n, ← hI, hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h1
  have : Subsingleton T.obj.ring := subsingleton_of_zero_eq_one h1.symm
  exact @ModuleCat.isZero_of_subsingleton T.obj.ring _ _ (Module.subsingleton T.obj.ring _)

/-- `Y = X`: the inclusion `M_D(X)_X → M_D(X)` is an equivalence.
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
theorem DCrystal.supportedOn_id_ι_isEquivalence :
    (ObjectProperty.ι _ : DCrystal.SupportedOn sh π (𝟙 X) ⥤ DCrystal sh X π).IsEquivalence where
  essSurj := ⟨fun M => ⟨⟨M, DCrystal.isSupportedOn_id M⟩, ⟨Iso.refl _⟩⟩⟩

/-- `Y = ∅`: the complement of the empty closed subscheme is all of `X`, so a D-crystal is
supported on `∅` iff every component `M_Ŝ`, `(S, Ŝ) ∈ X_cr`, is zero (`M_D(X)_∅ = 0`).
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
theorem DCrystal.isSupportedOn_iff_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (i : Y ⟶ X)
    [IsClosedImmersion i] (M : DCrystal sh X π) :
    DCrystal.isSupportedOn sh π i M ↔ ∀ T : X.Crystalline π, Limits.IsZero (M.obj T) := by
  refine ⟨fun h T => ?_, fun h T => h _⟩
  have H : Set.range T.obj.toX ⊆ Set.range i.complementOpens.ι := by
    rintro x -
    rw [Opens.range_ι]
    rintro ⟨y, -⟩
    exact isEmptyElim y
  let g := IsOpenImmersion.lift i.complementOpens.ι T.obj.toX H
  have hg : g ≫ i.complementOpens.ι = T.obj.toX := IsOpenImmersion.lift_fac _ _ _
  have : LocallyQuasiFinite (g ≫ i.complementOpens.ι) := hg ▸ T.obj.quasiFinite
  have : LocallyOfFiniteType (g ≫ i.complementOpens.ι) := hg ▸ T.obj.finiteType
  let T' : i.complementOpens.toScheme.Crystalline (i.complementOpens.ι ≫ π) :=
    ⟨⟨T.obj.ring, T.obj.structureMap, T.obj.ideal, g,
      LocallyQuasiFinite.of_comp g i.complementOpens.ι,
      locallyOfFiniteType_of_comp g i.complementOpens.ι, T.obj.ideal_fg,
      by rw [← Category.assoc, hg]; exact T.obj.toX_comp_π⟩, T.property⟩
  have e : (Crystalline.map i.complementOpens.ι rfl).obj T' = T := by
    obtain ⟨⟨R, s, I, j, hq, ht, hfg, hπ⟩, hT⟩ := T
    change (⟨⟨R, s, I, g ≫ i.complementOpens.ι, _, _, hfg, _⟩, hT⟩ : X.Crystalline π) = _
    simp only [hg]
  exact e ▸ h T'

/-- Support on `Y` is invariant under isomorphism of D-crystals: `M_D(X)_Y` is replete.
Catalogue: rt-def-full-subcategory-m-d-y-d-crystals-supported-y. -/
theorem DCrystal.isSupportedOn_isClosedUnderIsomorphisms {Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] : (DCrystal.isSupportedOn sh π i).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM T := by
    let e' := (DCrystal.restrictComplement sh π i).mapIso e
    exact (hM T).of_iso ⟨e'.inv.app T, e'.hom.app T,
      congrArg (fun f => DCrystal.Hom.app f T) e'.inv_hom_id,
      congrArg (fun f => DCrystal.Hom.app f T) e'.hom_inv_id⟩

end AlgebraicGeometry.Scheme
