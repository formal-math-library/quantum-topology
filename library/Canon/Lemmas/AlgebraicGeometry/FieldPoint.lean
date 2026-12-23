import Mathlib.AlgebraicGeometry.Birational.Birational

/-!
# Field-valued points and rational maps

A field-valued point of a scheme that lies in the domains of two partial maps with the same
germ (two representatives of one rational map) has the same image under both, as far as global
functions of the target can tell. A point lifts to the domain of the partial map of a morphism.
The identity partial isomorphism and the identity morphism give the same rational map. A scheme
has at most one morphism to `Spec ℚ`.
-/

open CategoryTheory

namespace AlgebraicGeometry

/-- Two equivalent partial maps `f`, `g : X ⇢ Y` take the same values at a field-valued point of
`X` lying in both domains: the global functions of `Y` pull back to the same elements of the
field. No reducedness or separatedness is needed, since the functions are compared in a field. -/
theorem Scheme.PartialMap.appTop_comp_eq_of_equiv {X Y : Scheme.{0}} {K : Type} [Field K]
    {f g : X.PartialMap Y} (hfg : f.equiv g) (q : Spec (.of K) ⟶ f.domain)
    (q' : Spec (.of K) ⟶ g.domain) (hq : q ≫ f.domain.ι = q' ≫ g.domain.ι) (y : Γ(Y, ⊤)) :
    (q ≫ f.hom).appTop y = (q' ≫ g.hom).appTop y := by
  obtain ⟨W, hW, hWl, hWr, e⟩ := hfg
  have hWU : W ≤ f.domain ⊓ g.domain := le_inf hWl hWr
  have hrange : Set.range (q ≫ f.domain.ι) ⊆ Set.range (f.domain ⊓ g.domain).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · exact (q t).2
    · rw [hq]; exact (q' t).2
  let r : Spec (.of K) ⟶ (f.domain ⊓ g.domain : X.Opens) :=
    IsOpenImmersion.lift (f.domain ⊓ g.domain).ι (q ≫ f.domain.ι) hrange
  have hr : r ≫ (f.domain ⊓ g.domain).ι = q ≫ f.domain.ι := IsOpenImmersion.lift_fac _ _ _
  have hrf : r ≫ X.homOfLE inf_le_left = q := by
    rw [← cancel_mono f.domain.ι, Category.assoc, Scheme.homOfLE_ι, hr]
  have hrg : r ≫ X.homOfLE inf_le_right = q' := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.homOfLE_ι, hr, hq]
  let a := X.homOfLE (inf_le_left : f.domain ⊓ g.domain ≤ f.domain) ≫ f.hom
  let b := X.homOfLE (inf_le_right : f.domain ⊓ g.domain ≤ g.domain) ≫ g.hom
  have hab : X.homOfLE hWU ≫ a = X.homOfLE hWU ≫ b := by
    simp only [a, b, ← Category.assoc, Scheme.homOfLE_homOfLE]
    exact e
  let d : Γ((f.domain ⊓ g.domain : X.Opens), ⊤) := a.appTop y - b.appTop y
  have hd : (X.homOfLE hWU).appTop d = 0 := by
    have h1 := congrArg (fun φ => φ.appTop y) hab
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
    simp only [d, map_sub, h1, sub_self]
  have hV : (f.domain ⊓ g.domain : X.Opens).toScheme.basicOpen d = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    exfalso
    obtain ⟨x, ⟨v', hv', rfl⟩, hxW⟩ := hW.inter_open_nonempty _
      ((f.domain ⊓ g.domain).ι.isOpenEmbedding.isOpenMap _
        ((f.domain ⊓ g.domain : X.Opens).toScheme.basicOpen d).isOpen)
      ⟨_, v, hv, rfl⟩
    have hmem : (⟨v'.1, hxW⟩ : W) ∈ X.homOfLE hWU ⁻¹ᵁ
        (f.domain ⊓ g.domain : X.Opens).toScheme.basicOpen d := by
      show X.homOfLE hWU ⟨v'.1, hxW⟩ ∈ (f.domain ⊓ g.domain : X.Opens).toScheme.basicOpen d
      rw [Scheme.homOfLE_apply' hWU v'.1 hxW]
      exact hv'
    rw [Scheme.preimage_basicOpen_top, hd, Scheme.basicOpen_zero] at hmem
    exact hmem
  have hrd : r.appTop d = 0 := by
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen_top, hV]
    rfl
  have h2 : (r ≫ a).appTop y = (r ≫ b).appTop y := by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hrd ⊢
    simp only [d, map_sub, sub_eq_zero] at hrd
    exact hrd
  simpa only [a, b, ← Category.assoc, hrf, hrg] using h2

/-- A point of `X` lifts to the domain (all of `X`) of the partial map of a morphism `f`, and
its image under the partial map is its image under `f`. -/
theorem Scheme.Hom.exists_lift_toPartialMap {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ X) :
    ∃ q : Spec (.of K) ⟶ f.toPartialMap.domain,
      q ≫ f.toPartialMap.domain.ι = p ∧ q ≫ f.toPartialMap.hom = p ≫ f :=
  ⟨p ≫ X.topIso.inv, (by simp : (p ≫ X.topIso.inv) ≫ (⊤ : X.Opens).ι = p),
    (by simp : (p ≫ X.topIso.inv) ≫ X.topIso.hom ≫ f = p ≫ f)⟩

/-- The identity morphism and the identity partial isomorphism give the same rational map. -/
theorem Scheme.PartialIso.toRationalMap_refl (X : Scheme.{0}) :
    (Scheme.PartialIso.refl X).toRationalMap = (Scheme.PartialMap.id X).toRationalMap := by
  refine congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.ext _ _ rfl ?_)
  change 𝟙 _ ≫ (⊤ : X.Opens).ι = (Scheme.isoOfEq _ _).hom ≫ X.topIso.hom ≫ 𝟙 _
  simp

/-- The inverse of the identity partial isomorphism gives the rational map of the identity. -/
theorem Scheme.PartialIso.toRationalMap_refl_symm (X : Scheme.{0}) :
    (Scheme.PartialIso.refl X).symm.toRationalMap = (Scheme.PartialMap.id X).toRationalMap := by
  refine congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.ext _ _ rfl ?_)
  change 𝟙 _ ≫ (⊤ : X.Opens).ι = (Scheme.isoOfEq _ _).hom ≫ X.topIso.hom ≫ 𝟙 _
  simp

/-- The inverse of the partial isomorphism of an isomorphism `φ` gives the rational map of
`φ⁻¹`. -/
theorem Scheme.PartialIso.toRationalMap_ofIso_symm {X Y : Scheme.{0}} (φ : X ≅ Y) :
    (Scheme.PartialIso.ofIso φ).symm.toRationalMap = φ.inv.toRationalMap := by
  refine congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.ext _ _ rfl ?_)
  change (Y.topIso.hom ≫ φ.inv ≫ X.topIso.inv) ≫ X.topIso.hom =
    (Scheme.isoOfEq _ _).hom ≫ Y.topIso.hom ≫ φ.inv
  simp

/-- The partial isomorphism of an isomorphism `φ` gives the rational map of `φ`. -/
theorem Scheme.PartialIso.toRationalMap_ofIso {X Y : Scheme.{0}} (φ : X ≅ Y) :
    (Scheme.PartialIso.ofIso φ).toRationalMap = φ.hom.toRationalMap := by
  refine congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.ext _ _ rfl ?_)
  change (X.topIso.hom ≫ φ.hom ≫ Y.topIso.inv) ≫ Y.topIso.hom =
    (Scheme.isoOfEq _ _).hom ≫ X.topIso.hom ≫ φ.hom
  simp

/-- The ring map of a morphism of affine schemes, read on global functions. -/
theorem ΓSpecIso_inv_appTop_hom {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
  simp

/-- A scheme has at most one morphism to `Spec ℚ`. -/
theorem hom_spec_rat_ext {Y : Scheme.{0}} (f g : Y ⟶ Spec (.of ℚ)) : f = g := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of ℚ)).inv]
  ext1
  exact RingHom.ext_rat _ _

end AlgebraicGeometry
