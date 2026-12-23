/-
Line bundles whose sections have no common zero and separate points.
-/
import Canon.Lemmas.Checks.AmpleSections.Separation
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointRatios
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Ampleness by the sections of the large powers

A line bundle on a proper scheme over an algebraically closed field is ample exactly when the
sections of all its large powers have no common zero and separate the closed points. If the sections
of one power do so, then the open set on which one of them has no zero is proper over the spectrum
of its functions and maps injectively to it, so it is affine.

## Main results

* `Checks.AmpleSections.isFinite_of_injOn`: proper maps that separate the closed points are finite.
* `Checks.AmpleSections.isAffineOpen_nonvanishingLocus`: the open sets are affine.
* `Checks.AmpleSections.isAmple_iff`: the criterion.
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Scheme.Modules
open StatementNotions

namespace Checks.AmpleSections

/-- On a Jacobson space a closed continuous map that is injective on the closed points is
injective. -/
theorem injective_of_isClosedMap {Y T : Type*} [TopologicalSpace Y] [JacobsonSpace Y] [T0Space Y]
    [TopologicalSpace T] {g : Y → T} (hg : Continuous g) (hcl : IsClosedMap g)
    (h : Set.InjOn g (closedPoints Y)) : Function.Injective g := by
  have key {a b : Y} (hab : g a = g b) : a ∈ closure {b} := by
    by_contra ha
    obtain ⟨x, ⟨hxa, hxb⟩, hx⟩ := nonempty_inter_closedPoints (Z := closure {a} \ closure {b})
      ⟨a, subset_closure rfl, ha⟩ (isClosed_closure.isLocallyClosed.inter
        isClosed_closure.isOpen_compl.isLocallyClosed)
    have hgx : g x ∈ closure (g '' {a}) :=
      image_closure_subset_closure_image hg (Set.mem_image_of_mem g hxa)
    obtain ⟨y, hyb, hy⟩ := closure_minimal (t := g '' closure {b})
      (by simpa [hab] using ⟨b, subset_closure rfl, rfl⟩) (hcl _ isClosed_closure) hgx
    have hcx : IsClosed {g x} := by simpa using hcl _ hx
    obtain ⟨z, ⟨hzb, hz⟩, hzc⟩ := nonempty_inter_closedPoints (Z := closure {b} ∩ g ⁻¹' {g x})
      ⟨y, hyb, hy⟩ (isClosed_closure.inter (hcx.preimage hg)).isLocallyClosed
    exact hxb (h hzc hx hz ▸ hzb)
  exact fun a b hab => ((specializes_iff_mem_closure.2 (key hab.symm)).antisymm
    (specializes_iff_mem_closure.2 (key hab))).eq

/-- **A proper map that separates the closed points is finite.** -/
theorem isFinite_of_injOn {Y T : Scheme.{u}} (g : Y ⟶ T) [IsProper g] [JacobsonSpace Y]
    (h : Set.InjOn g (closedPoints Y)) : IsFinite g :=
  have : LocallyQuasiFinite g :=
    .of_injective (injective_of_isClosedMap g.continuous g.isClosedMap h)
  .of_isProper_of_locallyQuasiFinite g

variable {X : Scheme.{u}} {L N : X.Modules} {k : Type u} [Field k]

/-- Two sections have a ratio where the first has no zero. -/
theorem exists_res_eq_smul (hN : N.IsInvertible) (s t : Γ(N, ⊤)) :
    ∃ h : Γ(X, nonvanishingLocus N s),
      N.res le_top t = h • N.res (le_top : nonvanishingLocus N s ≤ ⊤) s := by
  obtain ⟨h, hh⟩ := (isGenerator_res_nonvanishingLocus hN s _ le_rfl).2 (N.res le_top t)
  exact ⟨h, hh.symm.trans (by rw [res_self])⟩

/-- The ratios of two sections are inverse to each other. -/
theorem res_mul_res_eq_one (hN : N.IsInvertible) {s t : Γ(N, ⊤)} {h : Γ(X, nonvanishingLocus N s)}
    (hh : N.res le_top t = h • N.res (le_top : nonvanishingLocus N s ≤ ⊤) s)
    {a : Γ(X, nonvanishingLocus N t)}
    (ha : N.res le_top s = a • N.res (le_top : nonvanishingLocus N t ≤ ⊤) t) {W : X.Opens}
    (hs : W ≤ nonvanishingLocus N s) (ht : W ≤ nonvanishingLocus N t) :
    X.presheaf.map (homOfLE ht).op a * X.presheaf.map (homOfLE hs).op h = 1 := by
  refine (isGenerator_res_nonvanishingLocus hN s W hs).1 ?_
  change (_ * _) • N.res hs (N.res le_top s) = (1 : Γ(X, W)) • N.res hs (N.res le_top s)
  rw [one_smul, mul_smul, ← res_smul, ← hh, res_res, ← res_res le_top ht t, ← res_smul, ← ha,
    res_res, res_res]

/-- Let a map from the spectrum of a valuation ring send the generic point to the open set `U` where
`s` has no zero, so that the functions on `U` extend. If the sections have no common zero, the map
has its values in `U`. -/
theorem preimage_nonvanishingLocus_eq_top (hN : N.IsInvertible)
    (h₁ : ∀ x : X, ∃ t : Γ(N, ⊤), x ∈ nonvanishingLocus N t) (s : Γ(N, ⊤)) {R K : Type u}
    [CommRing R] [IsLocalRing R] [Field K] {φ : R →+* K} (hφ : Function.Injective φ)
    {l : Spec (.of R) ⟶ X} {i₁ : Spec (.of K) ⟶ (nonvanishingLocus N s).toScheme}
    {i₂ : Spec (.of R) ⟶ Spec Γ((nonvanishingLocus N s).toScheme, ⊤)}
    (hl : Spec.map (CommRingCat.ofHom φ) ≫ l = i₁ ≫ (nonvanishingLocus N s).ι)
    (hi : i₁ ≫ (nonvanishingLocus N s).toScheme.toSpecΓ =
      Spec.map (CommRingCat.ofHom φ) ≫ i₂) : l ⁻¹ᵁ nonvanishingLocus N s = ⊤ := by
  obtain ⟨t, hpt⟩ := h₁ (l (IsLocalRing.closedPoint R))
  obtain ⟨h, hh⟩ := exists_res_eq_smul hN s t
  obtain ⟨a, ha⟩ := exists_res_eq_smul hN t s
  have hV : ⊤ ≤ l ⁻¹ᵁ nonvanishingLocus N t :=
    ((IsLocalRing.closedPoint_mem_iff (l ⁻¹ᵁ nonvanishingLocus N t)).1 hpt).ge
  let a' := l.appLE _ ⊤ hV a
  let h₀ := (nonvanishingLocus N s).ι.appLE _ ⊤ (nonvanishingLocus N s).ι_preimage_self.ge h
  let h' := i₂.appTop ((Scheme.ΓSpecIso _).inv h₀)
  have key : (Spec.map (CommRingCat.ofHom φ)).appTop (a' * h') = 1 := by
    have e₁ : ⊤ ≤ (i₁ ≫ (nonvanishingLocus N s).ι) ⁻¹ᵁ nonvanishingLocus N s :=
      fun x _ => (i₁ x).2
    have e₂ : ⊤ ≤ (i₁ ≫ (nonvanishingLocus N s).ι) ⁻¹ᵁ nonvanishingLocus N t :=
      hl ▸ fun x _ => hV (Set.mem_univ _)
    have hA : (Spec.map (CommRingCat.ofHom φ)).appTop a' =
        (i₁ ≫ (nonvanishingLocus N s).ι).appLE _ ⊤ e₂ a := by
      have := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE
        (Spec.map (CommRingCat.ofHom φ)) l _ ⊤ ⊤ hV le_top) a
      simp only [hl] at this
      exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _).symm a').trans this
    have hB : (Spec.map (CommRingCat.ofHom φ)).appTop h' =
        (i₁ ≫ (nonvanishingLocus N s).ι).appLE _ ⊤ e₁ h := by
      have := Scheme.Hom.comp_appTop (Spec.map (CommRingCat.ofHom φ)) i₂
      rw [← hi, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at this
      refine (ConcreteCategory.congr_hom this _).symm.trans ?_
      rw [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
      exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _).symm h₀).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE i₁
          (nonvanishingLocus N s).ι _ ⊤ ⊤ (nonvanishingLocus N s).ι_preimage_self.ge le_top) h)
    have e₃ : ⊤ ≤ (i₁ ≫ (nonvanishingLocus N s).ι) ⁻¹ᵁ
        (nonvanishingLocus N s ⊓ nonvanishingLocus N t) := fun x hx => ⟨e₁ hx, e₂ hx⟩
    rw [map_mul, hA, hB, ← Scheme.Hom.map_appLE _ e₃ (homOfLE inf_le_right).op,
      ← Scheme.Hom.map_appLE _ e₃ (homOfLE inf_le_left).op, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ← map_mul, res_mul_res_eq_one hN hh ha, map_one]
  have hone : a' * h' = 1 := by
    refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1 (hφ ?_)
    refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
      (a' * h')).symm.trans ?_
    rw [ConcreteCategory.comp_apply, key, map_one, map_one, map_one]
  have hD : l ⁻¹ᵁ X.basicOpen a = ⊤ := by
    have := Scheme.basicOpen_appLE l ⊤ _ hV a
    rw [Scheme.basicOpen_of_isUnit _ (IsUnit.of_mul_eq_one _ hone), top_inf_eq] at this
    exact this.symm
  refine top_le_iff.1 (hD.ge.trans fun x hx => ?_)
  exact ((basicOpen_eq_inf (isGenerator_res_nonvanishingLocus hN t) ha).le hx).2

/-- Maps from the spectrum of a subring to an affine scheme are determined by their restrictions to
the spectrum of the ring. -/
theorem hom_ext_of_injective {R K : Type u} [CommRing R] [CommRing K] {φ : R →+* K}
    (hφ : Function.Injective φ) {A : CommRingCat.{u}} {a b : Spec (.of R) ⟶ Spec A}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ a = Spec.map (CommRingCat.ofHom φ) ≫ b) : a = b := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h' := Spec.map_injective h
  congr 1
  ext x
  exact hφ (ConcreteCategory.congr_hom h' x)

/-- **The open set on which a section has no zero is affine**, if on a proper scheme over a field
the sections of a line bundle have no common zero and separate the closed points. -/
theorem isAffineOpen_nonvanishingLocus (f : X ⟶ Spec (.of k)) [IsProper f] (hN : N.IsInvertible)
    (h₁ : ∀ x : X, ∃ t : Γ(N, ⊤), x ∈ nonvanishingLocus N t)
    (h₂ : ∀ x y : X, IsClosed {x} → IsClosed {y} → x ≠ y →
      ∃ t : Γ(N, ⊤), x ∉ nonvanishingLocus N t ∧ y ∈ nonvanishingLocus N t) (s : Γ(N, ⊤)) :
    IsAffineOpen (nonvanishingLocus N s) := by
  let U := nonvanishingLocus N s
  let g := U.toScheme.toSpecΓ
  let q : Spec Γ(U.toScheme, ⊤) ⟶ Spec (.of k) :=
    Spec.map (U.ι ≫ f).appTop ≫ inv (Spec (.of k)).toSpecΓ
  have hq : g ≫ q = U.ι ≫ f := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  have : LocallyOfFiniteType (g ≫ q) := hq ▸ inferInstance
  have : IsSeparated (g ≫ q) := hq ▸ inferInstance
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g q
  have : IsSeparated g := .of_comp g q
  have : UniversallyClosed g := .of_valuativeCriterion g <| by
    rintro ⟨R, K, i₁, i₂, ⟨w⟩⟩
    have hf : ValuativeCriterion.Existence f :=
      (UniversallyClosed.eq_valuativeCriterion.le _ _ f inferInstance).1
    obtain ⟨l, hl, -⟩ := (hf ⟨R, K, i₁ ≫ U.ι, i₂ ≫ q, ⟨by
      rw [Category.assoc, ← hq, reassoc_of% w]⟩⟩).exists_lift
    have hU := preimage_nonvanishingLocus_eq_top hN h₁ s (IsFractionRing.injective R K) hl w
    have hr : Set.range l ⊆ Set.range U.ι := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨l x, hU.ge (Set.mem_univ x)⟩, rfl⟩
    have hi : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ IsOpenImmersion.lift U.ι l hr =
        i₁ := by
      rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, hl]
    refine ⟨⟨⟨IsOpenImmersion.lift U.ι l hr, hi, ?_⟩⟩⟩
    rw [← hi, Category.assoc] at w
    exact hom_ext_of_injective (IsFractionRing.injective R K) w
  have : IsProper g := {}
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace U.toScheme := LocallyOfFiniteType.jacobsonSpace U.ι
  have hclosed {x : U.toScheme} (hx : x ∈ closedPoints U.toScheme) : IsClosed {U.ι x} :=
    U.ι.isOpenEmbedding.preimage_closedPoints.ge hx
  have : IsFinite g := isFinite_of_injOn g fun x hx y hy hxy => by
    by_contra hne
    obtain ⟨t, hxt, hyt⟩ := h₂ (U.ι x) (U.ι y) (hclosed hx) (hclosed hy)
      fun h => hne (U.ι.isOpenEmbedding.injective h)
    obtain ⟨h, hh⟩ := exists_res_eq_smul hN s t
    have hD := basicOpen_eq_inf (isGenerator_res_nonvanishingLocus hN s) hh
    have hmem (z : U.toScheme) : g z ∈ PrimeSpectrum.basicOpen
        (U.ι.appLE U ⊤ U.ι_preimage_self.ge h) ↔ U.ι z ∈ nonvanishingLocus N t := by
      change z ∈ g ⁻¹ᵁ PrimeSpectrum.basicOpen _ ↔ _
      rw [Scheme.toSpecΓ_preimage_basicOpen, Scheme.basicOpen_appLE, top_inf_eq, hD]
      exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
    exact hxt ((hmem x).1 (hxy ▸ (hmem y).2 hyt))
  exact isAffine_of_isAffineHom g

/-- **The criterion.** A line bundle on a proper scheme over an algebraically closed field is ample
exactly when the sections of all its large powers have no common zero and separate the points of the
variety, which are the closed points of the scheme. -/
theorem isAmple_iff [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [IsProper f] (hL : L.IsInvertible) :
    IsAmple L ↔ ∀ᶠ n in Filter.atTop,
      (∀ x : X, IsClosed {x} → ∃ t : Γ(tensorPower L n, ⊤), x ∈ nonvanishingLocus _ t) ∧
        ∀ x y : X, IsClosed {x} → IsClosed {y} → x ≠ y →
          ∃ t : Γ(tensorPower L n, ⊤), x ∉ nonvanishingLocus _ t ∧ y ∈ nonvanishingLocus _ t := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [eventually_forall_exists_mem h, eventually_forall_exists_notMem f h]
      with n h₁ h₂
    exact ⟨fun x _ => h₁ x, fun x y hx _ => h₂ x y hx⟩
  · obtain ⟨n, ⟨h₁, h₂⟩, hn⟩ := (h.and (Filter.eventually_ge_atTop 1)).exists
    have h₁' (x : X) : ∃ t : Γ(tensorPower L n, ⊤), x ∈ nonvanishingLocus _ t := by
      obtain ⟨z, hzx, hz⟩ := nonempty_inter_closedPoints (Z := closure {x})
        ⟨x, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
      obtain ⟨t, ht⟩ := h₁ z hz
      exact ⟨t, (specializes_iff_mem_closure.2 hzx).mem_open (nonvanishingLocus _ t).2 ht⟩
    have hN := isInvertible_tensorPower hL n
    refine (isAmple_tensorPower_iff hL hn).1 (isAmple_of_sections hN fun x => ?_)
    obtain ⟨s, hs⟩ := h₁' x
    exact ⟨s, hs, isAffineOpen_nonvanishingLocus f hN h₁' h₂ s⟩

end Checks.AmpleSections
