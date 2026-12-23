import Canon.ClassicalLanglands.DModule.CharacteristicVariety
import Canon.ClassicalLanglands.DModule.CotangentBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.ChartLocus

/-!
# Tests for the characteristic variety

`D_X` has the whole cotangent bundle as characteristic variety, the zero module the empty set,
and `O_X` the zero section, which the projection maps homeomorphically onto `X`. In positive
dimension this is not the whole bundle. For a coherent module on a smooth scheme in
characteristic zero it is closed and is the characteristic locus in each chart.
-/

section

universe u

noncomputable section

namespace ClassicalLanglands.CharacteristicVarietyTests

open AlgebraicGeometry CategoryTheory DerivedGeometry OrderFiltrationTests GoodFiltrationTests
  CotangentBundleTests Opposite

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- Every point of the cotangent bundle lies in a chart. -/
theorem exists_chart (x : cotangentBundle X) :
    ∃ U y, cotangentChart X U y = x :=
  exists_chart_eq X x

/-- The characteristic variety of the zero module is empty. -/
theorem characteristicVariety_of_subsingleton (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (h : ∀ U, Subsingleton (dSections M U)) : characteristicVariety M = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨U, 𝔭, h𝔭, -⟩ := mem_characteristicVariety.1 hx
  have := h U.1
  rwa [characteristicLocus_of_subsingleton] at h𝔭

/-- `Ch(D_X)` is the whole cotangent bundle. -/
theorem characteristicVariety_operators :
    characteristicVariety (SheafOfModules.unit (differentialOperatorSheaf X)) = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun x => ?_
  obtain ⟨U, y, rfl⟩ := exists_chart X x
  refine mem_characteristicVariety.2 ⟨U, y, ?_, rfl⟩
  change y ∈ characteristicLocus X U.1 (differentialOperatorsOn X U.1)
  rw [characteristicLocus_self U.2.isCompact]
  trivial

/-- In each chart the characteristic variety of `O_X` is the zero section. -/
theorem characteristicLocus_structureModule (U : X.left.Opens) :
    characteristicLocus X U (dSections (structureModule X) U) =
      Set.range (PrimeSpectrum.comap (zeroSection U)) :=
  characteristicLocus_functions (U := U)

/-- The zero section is compatible with restriction. -/
theorem zeroSection_restrict {U U' : X.left.Opens} (h : U' ≤ U) :
    (zeroSection U').comp (restrictSymbols X h) =
      (restrictSections X h).toRingHom.comp (zeroSection U) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun f => ?_)
  change ((Polynomial.map (restrictOperators X h).toRingHom f.1).coeff 0).1 ⟨U', le_rfl⟩ 1 =
    restrictSections X h ((f.1.coeff 0).1 ⟨U, le_rfl⟩ 1)
  rw [Polynomial.coeff_map, (f.1.coeff 0).2.1 ⟨U, le_rfl⟩ ⟨U', h⟩ h, map_one (restrictSections X h)]
  rfl

/-- The zero section over an affine open agrees with that over a smaller one. -/
theorem zeroSection_compat {U W : X.left.affineOpens} (h : W.1 ≤ U.1)
    (q : PrimeSpectrum Γ(X.left, W.1)) :
    cotangentChart X W (PrimeSpectrum.comap (zeroSection W.1) q) =
      cotangentChart X U (PrimeSpectrum.comap (zeroSection U.1)
        (PrimeSpectrum.comap (restrictSections X h).toRingHom q)) := by
  rw [← chart_restrict X h, ← PrimeSpectrum.comap_comp_apply, zeroSection_restrict,
    PrimeSpectrum.comap_comp_apply]

/-- `Ch(O_X)` is the zero section. -/
theorem characteristicVariety_structureModule :
    characteristicVariety (structureModule X) =
      ⋃ U : X.left.affineOpens, Set.range fun q =>
        cotangentChart X U (PrimeSpectrum.comap (zeroSection U.1) q) := by
  rw [characteristicVariety]
  refine Set.iUnion_congr fun U => ?_
  rw [characteristicLocus_structureModule]
  exact (Set.range_comp _ _).symm

/-- Points of the zero section over the same point of `X` agree. -/
theorem zeroSection_eq_of_projection_eq {U V : X.left.affineOpens}
    (q : PrimeSpectrum Γ(X.left, U.1)) (q' : PrimeSpectrum Γ(X.left, V.1))
    (e : U.2.fromSpec.base q = V.2.fromSpec.base q') :
    cotangentChart X U (PrimeSpectrum.comap (zeroSection U.1) q) =
      cotangentChart X V (PrimeSpectrum.comap (zeroSection V.1) q') := by
  have hxU : U.2.fromSpec.base q ∈ U.1 :=
    (Set.ext_iff.1 U.2.range_fromSpec _).1 ⟨q, rfl⟩
  have hxV : U.2.fromSpec.base q ∈ V.1 :=
    e ▸ (Set.ext_iff.1 V.2.range_fromSpec _).1 ⟨q', rfl⟩
  obtain ⟨W, hW, hxW, hWle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    X.left.isBasis_affineOpens (U := U.1 ⊓ V.1) (x := U.2.fromSpec.base q) ⟨hxU, hxV⟩
  obtain ⟨w, hw⟩ := (Set.ext_iff.1 hW.range_fromSpec _).2 hxW
  have key : ∀ (T : X.left.affineOpens) (h : W ≤ T.1) (t : PrimeSpectrum Γ(X.left, T.1)),
      T.2.fromSpec.base t = U.2.fromSpec.base q →
        PrimeSpectrum.comap (restrictSections X h).toRingHom w = t := fun T h t ht => by
    have := T.2.isOpenImmersion_fromSpec
    apply T.2.fromSpec.isOpenEmbedding.injective
    refine Eq.trans ?_ (hw.trans ht.symm)
    exact congrArg (fun (g : Spec Γ(X.left, W) ⟶ X.left) => g.base w)
      (T.2.map_fromSpec hW (homOfLE h).op)
  rw [← key U (hWle.trans inf_le_left) q rfl, ← key V (hWle.trans inf_le_right) q' e.symm]
  exact (zeroSection_compat X (U := U) (W := ⟨W, hW⟩) (hWle.trans inf_le_left) w).symm.trans
    (zeroSection_compat X (U := V) (W := ⟨W, hW⟩) (hWle.trans inf_le_right) w)

/-- The projection of `Ch(O_X)` to `X` is a bijection. -/
theorem projection_bijective_structureModule :
    Function.Bijective fun x : characteristicVariety (structureModule X) =>
      cotangentProjection X x.1 := by
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    rw [characteristicVariety_structureModule, Set.mem_iUnion] at hx hy
    obtain ⟨U, q, rfl⟩ := hx
    obtain ⟨V, q', rfl⟩ := hy
    exact Subtype.ext (zeroSection_eq_of_projection_eq X q q'
      ((projection_zeroSection X U q).symm.trans (e.trans (projection_zeroSection X V q'))))
  · obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := ⊤) (x := x) trivial
    obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hU.range_fromSpec _).2 hxU
    refine ⟨⟨cotangentChart X ⟨U, hU⟩ (PrimeSpectrum.comap (zeroSection U) q), ?_⟩,
      projection_zeroSection X ⟨U, hU⟩ q⟩
    rw [characteristicVariety_structureModule, Set.mem_iUnion]
    exact ⟨⟨U, hU⟩, q, rfl⟩

/-- The projection identifies `Ch(O_X)`, the zero section, with `X`. -/
theorem isHomeomorph_projection_structureModule :
    IsHomeomorph fun x : characteristicVariety (structureModule X) =>
      cotangentProjection X x.1 := by
  let e := Equiv.ofBijective _ (projection_bijective_structureModule X)
  have hc : Continuous fun x : characteristicVariety (structureModule X) =>
      cotangentProjection X x.1 :=
    (cotangentProjection X).continuous.comp continuous_subtype_val
  refine (Homeomorph.mk e hc ?_).isHomeomorph
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⊤) (x := x) trivial
  obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hU.range_fromSpec _).2 hxU
  have := hU.isOpenImmersion_fromSpec
  have hemb := hU.fromSpec.isOpenEmbedding
  rw [← hemb.continuousAt_iff, Topology.IsInducing.subtypeVal.continuousAt_iff]
  have he : (fun y => ((e.symm (hU.fromSpec.base y)) : cotangentBundle X)) = fun y =>
      cotangentChart X ⟨U, hU⟩ (PrimeSpectrum.comap (zeroSection U) y) := by
    funext y
    have hy : cotangentChart X ⟨U, hU⟩ (PrimeSpectrum.comap (zeroSection U) y) ∈
        characteristicVariety (structureModule X) := by
      rw [characteristicVariety_structureModule, Set.mem_iUnion]
      exact ⟨⟨U, hU⟩, y, rfl⟩
    exact congrArg Subtype.val ((e.symm_apply_eq (y := ⟨_, hy⟩)).2
      (projection_zeroSection X ⟨U, hU⟩ y).symm)
  exact ((cotangentChart X ⟨U, hU⟩).hom.continuous.comp
    (PrimeSpectrum.continuous_comap _)).continuousAt.congr (Filter.Eventually.of_forall fun y =>
      (congrFun he y).symm)

/-- In positive dimension `Ch(O_X)` is not the whole cotangent bundle. -/
theorem characteristicVariety_structureModule_ne_univ {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsAffine X.left] {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n)) [Nontrivial Γ(X.left, ⊤)] (i : Fin n) :
    characteristicVariety (structureModule X) ≠ Set.univ := by
  intro h
  refine projection_not_injective X c i fun x y e => ?_
  have hx : x ∈ characteristicVariety (structureModule X) := h ▸ trivial
  have hy : y ∈ characteristicVariety (structureModule X) := h ▸ trivial
  exact congrArg Subtype.val
    ((projection_bijective_structureModule X).1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e)

/-- For a coherent module on a smooth scheme it is closed and is the locus in each chart. -/
theorem isClosed_and_preimage_characteristicVariety {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (hfin : ∀ U : X.left.affineOpens,
      Module.Finite (differentialOperatorsOn X U.1) (dSections M U.1)) :
    IsClosed (characteristicVariety M) ∧ ∀ U : X.left.affineOpens,
      cotangentChart X U ⁻¹' characteristicVariety M =
        characteristicLocus X U.1 (dSections M U.1) :=
  have h : IsCoherentDModule M :=
    isCoherentDModule_iff_forall_finite.2 ⟨hM, fun _ hU => hfin ⟨_, hU⟩⟩
  ⟨isClosed_characteristicVariety h, cotangentChart_preimage_characteristicVariety h⟩

end ClassicalLanglands.CharacteristicVarietyTests

end

end
