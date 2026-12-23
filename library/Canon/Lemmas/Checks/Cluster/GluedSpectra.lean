/-
The scheme glued from the spectra of subalgebras of a field, and its regular functions.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Gluing the spectra of subalgebras of a field

The spectra of a family of subalgebras `R v` of a field `K` are glued along their common open parts:
two of them along the largest open subsets on which the birational map between them, the identity of
`K`, is an isomorphism. The result is a scheme, which need not be separated. When the spectra have
the same generic point in it, its regular functions are the elements of `K` that lie in all the
subalgebras.

## Main definitions

* `Checks.GluedSpectra.glued R`: the glued scheme.
* `Checks.GluedSpectra.chart R v`: the open immersion of the spectrum of `R v`.
* `Checks.GluedSpectra.value R v`: the value in `K` of a regular function on the glued scheme.

## Main results

* `Checks.GluedSpectra.chart_eq_chart_iff`: the points that are glued.
* `Checks.GluedSpectra.range_value`: the regular functions.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace Checks.GluedSpectra

variable {A K : Type u} [CommRing A] [Field K] [Algebra A K]

/-- The map of spectra given by an inclusion of subalgebras. -/
abbrev specMap {S T : Subalgebra A K} (h : S ≤ T) : Spec (.of T) ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)

/-- The generic point with values in the field. -/
abbrev point (S : Subalgebra A K) : Spec (.of K) ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom S.val.toRingHom)

/-- The maps of spectra given by two inclusions `S ≤ T` and `T ≤ U` compose to the one given by
`S ≤ U`. -/
theorem specMap_comp {S T U : Subalgebra A K} (h : S ≤ T) (h' : T ≤ U) :
    specMap h' ≫ specMap h = specMap (h.trans h') := by
  rw [specMap, specMap, ← Spec.map_comp]
  rfl

/-- The map of spectra given by the inclusion of a subalgebra in itself is the identity. -/
theorem specMap_refl (S : Subalgebra A K) : specMap le_rfl = 𝟙 (Spec (.of S)) :=
  Spec.map_id _

/-- The map of spectra given by an inclusion of subalgebras sends the generic point to the generic
point. -/
theorem point_specMap {S T : Subalgebra A K} (h : S ≤ T) : point T ≫ specMap h = point S := by
  rw [point, specMap, ← Spec.map_comp]
  rfl

/-- A map between two spectra over the spectrum of a common subalgebra is given by an inclusion,
when the target embeds in the latter. -/
theorem exists_eq_specMap {S T U : Subalgebra A K} (hT : S ≤ T) (hU : S ≤ U) [Mono (specMap hU)]
    (g : Spec (.of T) ⟶ Spec (.of U)) (hg : g ≫ specMap hU = specMap hT) :
    ∃ h : U ≤ T, g = specMap h := by
  have h1 : point T ≫ g = point U := by
    rw [← cancel_mono (specMap hU), Category.assoc, hg, point_specMap, point_specMap]
  rw [← Spec.map_preimage g, point, point, ← Spec.map_comp] at h1
  have h2 : ∀ u : U, ((Spec.preimage g).hom u : K) = u := fun u =>
    congrArg (fun f => f.hom u) (Spec.map_injective h1)
  have h : U ≤ T := fun u hu => by
    have h3 := ((Spec.preimage g).hom ⟨u, hu⟩).2
    rwa [h2] at h3
  refine ⟨h, ?_⟩
  rw [← Spec.map_preimage g]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun u => Subtype.ext (h2 u)))

/-- An open part contained in another open part within the spectrum of a common subalgebra. -/
theorem exists_isOpenImmersion_specMap {S T U : Subalgebra A K} (hT : S ≤ T) (hU : S ≤ U)
    [IsOpenImmersion (specMap hT)] [IsOpenImmersion (specMap hU)]
    (h : Set.range (specMap hT) ⊆ Set.range (specMap hU)) :
    ∃ h : U ≤ T, IsOpenImmersion (specMap h) := by
  have hg := IsOpenImmersion.lift_fac (specMap hU) (specMap hT) h
  obtain ⟨h', e⟩ := exists_eq_specMap hT hU _ hg
  rw [e] at hg
  have : IsOpenImmersion (specMap h' ≫ specMap hU) := hg ▸ inferInstance
  exact ⟨h', .of_comp _ (specMap hU)⟩

/-- The subalgebra obtained by inverting an element. -/
def away (S : Subalgebra A K) (f : K) : Subalgebra A K :=
  Algebra.adjoin A (insert f⁻¹ S)

/-- A subalgebra is contained in the one obtained from it by inverting an element. -/
theorem le_away (S : Subalgebra A K) (f : K) : S ≤ away S f :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

/-- The subalgebra obtained by inverting an element contains the inverse of this element. -/
theorem inv_mem_away (S : Subalgebra A K) (f : K) : f⁻¹ ∈ away S f :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- An element of the subalgebra obtained by inverting `f` lies in `S` after multiplication with
some power of `f`. -/
theorem exists_mul_pow_mem {S : Subalgebra A K} {f : K} (hf : f ∈ S) (hf0 : f ≠ 0) {x : K}
    (hx : x ∈ away S f) : ∃ n : ℕ, x * f ^ n ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, by rw [pow_one, inv_mul_cancel₀ hf0]; exact one_mem S⟩
    · exact ⟨0, by rwa [pow_zero, mul_one]⟩
  | algebraMap a => exact ⟨0, by rw [pow_zero, mul_one]; exact S.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, mul_comm (f ^ m) (f ^ n), ← mul_assoc y]
    exact add_mem (mul_mem hm (pow_mem hf n)) (mul_mem hn (pow_mem hf m))
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem hm hn⟩

/-- Inverting a nonzero element `f` of a subalgebra gives its localization at the powers of `f`. -/
theorem isLocalization_away {S : Subalgebra A K} (f : S) (hf0 : (f : K) ≠ 0) :
    letI := (Subalgebra.inclusion (le_away S f)).toRingHom.toAlgebra
    IsLocalization.Away f (away S f) := by
  let _ := (Subalgebra.inclusion (le_away S f)).toRingHom.toAlgebra
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (IsUnit.of_mul_eq_one ⟨_, inv_mem_away S f⟩ (Subtype.ext (mul_inv_cancel₀ hf0))).pow n
  · obtain ⟨n, hn⟩ := exists_mul_pow_mem f.2 hf0 z.2
    exact ⟨⟨⟨_, hn⟩, ⟨f ^ n, n, rfl⟩⟩, Subtype.ext (by rfl)⟩
  · rw [Subtype.ext_iff] at h
    exact congrArg _ (Subtype.ext h)

/-- The spectrum of the subalgebra obtained by inverting a nonzero element is an open part of the
spectrum. -/
theorem isOpenImmersion_away {S : Subalgebra A K} (f : S) (hf0 : (f : K) ≠ 0) :
    IsOpenImmersion (specMap (le_away S f)) := by
  let _ := (Subalgebra.inclusion (le_away S f)).toRingHom.toAlgebra
  have := isLocalization_away f hf0
  exact IsOpenImmersion.of_isLocalization f

/-- This open part consists of the prime ideals that do not contain `f`. -/
theorem range_away {S : Subalgebra A K} (f : S) (hf0 : (f : K) ≠ 0) :
    Set.range (specMap (le_away S f)) = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum S)) := by
  let _ := (Subalgebra.inclusion (le_away S f)).toRingHom.toAlgebra
  have := isLocalization_away f hf0
  exact PrimeSpectrum.localization_away_comap_range (away S f) f

variable {V : Type*} (R : V → Subalgebra A K)

/-- The open parts of the spectra of the `R v` that are spectra of subalgebras. -/
def Part : Type u :=
  {S : Subalgebra A K // ∃ v, ∃ h : R v ≤ S, IsOpenImmersion (specMap h)}

namespace Part

instance : Preorder (Part R) where
  le S T := ∃ h : T.1 ≤ S.1, IsOpenImmersion (specMap h)
  le_refl S := ⟨le_rfl, by rw [specMap_refl]; infer_instance⟩
  le_trans S T U hST hTU := by
    obtain ⟨h, _⟩ := hST
    obtain ⟨h', _⟩ := hTU
    exact ⟨h'.trans h, by rw [← specMap_comp h' h]; infer_instance⟩

/-- The spectra of the parts. -/
def diagram : Part R ⥤ Scheme.{u} where
  obj S := Spec (.of S.1)
  map f := specMap (leOfHom f).fst
  map_id S := specMap_refl S.1
  map_comp f g := (specMap_comp (leOfHom g).fst (leOfHom f).fst).symm

instance isOpenImmersion_map {S T : Part R} (f : S ⟶ T) : IsOpenImmersion ((diagram R).map f) :=
  (leOfHom f).snd

instance : (diagram R ⋙ Scheme.forget).IsLocallyDirected where
  cond {S T U} f g x y h := by
    obtain ⟨hS, _⟩ := leOfHom f
    obtain ⟨hT, _⟩ := leOfHom g
    change specMap hS x = specMap hT y at h
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, ha'⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
        (show specMap hS x ∈ Set.range (specMap hS) ∩ Set.range (specMap hT) from
          ⟨⟨x, rfl⟩, ⟨y, h.symm⟩⟩)
        ((specMap hS).isOpenEmbedding.isOpen_range.inter (specMap hT).isOpenEmbedding.isOpen_range)
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      rw [show a = 0 from Subtype.ext h0, PrimeSpectrum.basicOpen_zero] at ha
      exact ha
    have := isOpenImmersion_away a ha0
    rw [← range_away a ha0] at ha ha'
    obtain ⟨hSW, hSW'⟩ := exists_isOpenImmersion_specMap (le_away U.1 a) hS
      (ha'.trans Set.inter_subset_left)
    obtain ⟨hTW, hTW'⟩ := exists_isOpenImmersion_specMap (le_away U.1 a) hT
      (ha'.trans Set.inter_subset_right)
    obtain ⟨z, hz⟩ := ha
    obtain ⟨v, hv, _⟩ := U.2
    let W : Part R := ⟨away U.1 a, v, hv.trans (le_away U.1 a), by
      rw [← specMap_comp hv (le_away U.1 a)]; infer_instance⟩
    refine ⟨W, homOfLE ⟨hSW, hSW'⟩, homOfLE ⟨hTW, hTW'⟩, z, ?_, ?_⟩
    · apply (specMap hS).isOpenEmbedding.injective
      rw [← hz, ← specMap_comp hS hSW]
      rfl
    · apply (specMap hT).isOpenEmbedding.injective
      rw [← h, ← hz, ← specMap_comp hT hTW]
      rfl

end Part

/-- The scheme glued from the spectra of the subalgebras `R v`. -/
def glued : Scheme.{u} :=
  colimit (Part.diagram R)

/-- The spectrum of `R v` as a part. -/
def whole (v : V) : Part R :=
  ⟨R v, v, le_rfl, by rw [specMap_refl]; infer_instance⟩

/-- The chart of `v`. -/
def chart (v : V) : Spec (.of (R v)) ⟶ glued R :=
  colimit.ι (Part.diagram R) (whole R v)

instance (v : V) : IsOpenImmersion (chart R v) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (Part.diagram R) (whole R v)))

/-- Every point of the glued scheme lies in one of the charts. -/
theorem exists_chart_eq (x : glued R) : ∃ v, ∃ y, chart R v y = x := by
  obtain ⟨S, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (Part.diagram R) x
  obtain ⟨v, hv, hv'⟩ := S.2
  refine ⟨v, specMap hv y, ?_⟩
  rw [← colimit.w (Part.diagram R) (homOfLE ⟨hv, hv'⟩ : S ⟶ whole R v)]
  rfl

/-- Two points of charts are glued exactly when they are one point of a common open part. -/
theorem chart_eq_chart_iff {v w : V} (x : Spec (.of (R v))) (y : Spec (.of (R w))) :
    chart R v x = chart R w y ↔ ∃ (S : Subalgebra A K) (hv : R v ≤ S) (hw : R w ≤ S),
      IsOpenImmersion (specMap hv) ∧ IsOpenImmersion (specMap hw) ∧
        ∃ z, specMap hv z = x ∧ specMap hw z = y := by
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (Part.diagram R) (i := whole R v)
    (j := whole R w)).trans ⟨?_, ?_⟩
  · rintro ⟨S, f, g, z, hx, hy⟩
    exact ⟨S.1, (leOfHom f).fst, (leOfHom g).fst, (leOfHom f).snd, (leOfHom g).snd, z, hx, hy⟩
  · rintro ⟨S, hv, hw, hv', hw', z, hx, hy⟩
    exact ⟨⟨S, v, hv, hv'⟩, homOfLE ⟨hv, hv'⟩, homOfLE ⟨hw, hw'⟩, z, hx, hy⟩

/-- Two charts with a common open part have the same generic point. -/
theorem point_chart_eq {v w : V} {S : Subalgebra A K} (hv : R v ≤ S) (hw : R w ≤ S)
    (hv' : IsOpenImmersion (specMap hv)) (hw' : IsOpenImmersion (specMap hw)) :
    point (R v) ≫ chart R v = point (R w) ≫ chart R w := by
  let P : Part R := ⟨S, v, hv, hv'⟩
  have h1 : specMap hv ≫ chart R v = colimit.ι (Part.diagram R) P :=
    colimit.w (Part.diagram R) (homOfLE ⟨hv, hv'⟩ : P ⟶ whole R v)
  have h2 : specMap hw ≫ chart R w = colimit.ι (Part.diagram R) P :=
    colimit.w (Part.diagram R) (homOfLE ⟨hw, hw'⟩ : P ⟶ whole R w)
  rw [← point_specMap hv, ← point_specMap hw, Category.assoc, Category.assoc, h1, h2]

/-- A regular function on the glued scheme, read in the chart of `v` as an element of the field. -/
def value (v : V) : Γ(glued R, ⊤) →+* K :=
  (R v).val.toRingHom.comp
    ((Scheme.ΓSpecIso (.of (R v))).hom.hom.comp (chart R v).appTop.hom)

variable {R}

/-- The value of a function does not depend on the chart, when the generic points agree. -/
theorem value_eq {v w : V} (h : point (R v) ≫ chart R v = point (R w) ≫ chart R w) :
    value R v = value R w := by
  have key (v : V) : (chart R v).appTop ≫ (Scheme.ΓSpecIso (.of (R v))).hom ≫
      CommRingCat.ofHom (R v).val.toRingHom =
        (point (R v) ≫ chart R v).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact congrArg CommRingCat.Hom.hom ((key v).trans (h ▸ (key w).symm))

/-- The generic point is dominant in every chart. -/
theorem isDominant_point (S : Subalgebra A K) : IsDominant (point S) := by
  refine isDominant_of_of_appTop_injective fun a b h => ?_
  have h' := congrArg (Scheme.ΓSpecIso (.of K)).hom h
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality] at h'
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).hom).1
    (Subtype.coe_injective h')

variable (hR : ∀ v w, point (R v) ≫ chart R v = point (R w) ≫ chart R w)

include hR

/-- A regular function is determined by its value. -/
theorem value_injective (v : V) : Function.Injective (value R v) := by
  intro f g h
  refine Scheme.OpenCover.ext_elem f g
    (.mkOfCovers V (fun v => Spec (.of (R v))) (chart R) (exists_chart_eq R)) fun w => ?_
  rw [value_eq (hR v w)] at h
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (R w))).hom).1
    (Subtype.coe_injective h)

/-- **The regular functions on the glued scheme are the elements of the field that lie in all the
subalgebras.** -/
theorem range_value (v : V) : (value R v).range = (⨅ v, R v).toSubring := by
  ext F
  constructor
  · rintro ⟨f, rfl⟩
    rw [Subalgebra.mem_toSubring, Algebra.mem_iInf]
    intro w
    rw [value_eq (hR v w)]
    exact Subtype.property _
  · intro hF
    let c : (glued R).OpenCover :=
      .mkOfCovers V (fun v => Spec (.of (R v))) (chart R) (exists_chart_eq R)
    have hc (v w : V) : pullback.fst (chart R v) (chart R w) ≫ specMap (iInf_le R v) =
        pullback.snd (chart R v) (chart R w) ≫ specMap (iInf_le R w) := by
      let p := pullback.lift _ _ (hR v w)
      have hp : p ≫ pullback.fst _ _ = point (R v) := pullback.lift_fst _ _ _
      have hq : p ≫ pullback.snd _ _ = point (R w) := pullback.lift_snd _ _ _
      have : IsDominant (p ≫ pullback.fst (chart R v) (chart R w)) := hp ▸ isDominant_point _
      have : IsDominant p := IsDominant.of_comp_of_isOpenImmersion p (pullback.fst _ _)
      have : IsReduced (pullback (chart R v) (chart R w)) :=
        isReduced_of_isOpenImmersion (pullback.fst (chart R v) (chart R w))
      refine ext_of_isDominant p ?_
      rw [← Category.assoc, ← Category.assoc, hp, hq, point_specMap, point_specMap]
    have h : chart R v ≫ c.glueMorphisms (fun v => specMap (iInf_le R v)) hc =
        specMap (iInf_le R v) := c.ι_glueMorphisms _ _ v
    refine ⟨(c.glueMorphisms (fun v => specMap (iInf_le R v)) hc).appTop
      ((Scheme.ΓSpecIso (.of ↥(⨅ v, R v))).inv ⟨F, hF⟩), ?_⟩
    have h' : (Scheme.ΓSpecIso (.of ↥(⨅ v, R v))).inv ≫
        (c.glueMorphisms (fun v => specMap (iInf_le R v)) hc).appTop ≫ (chart R v).appTop ≫
          (Scheme.ΓSpecIso (.of (R v))).hom =
            CommRingCat.ofHom (Subalgebra.inclusion (iInf_le R v)).toRingHom := by
      rw [← Category.assoc (Scheme.Hom.appTop _), ← Scheme.Hom.comp_appTop, h,
        Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact congrArg (fun g => ((g.hom ⟨F, hF⟩ : R v) : K)) h'

end Checks.GluedSpectra
