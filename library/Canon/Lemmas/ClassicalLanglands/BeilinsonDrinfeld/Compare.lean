import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Chart
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartChange
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Bands and twist coordinates do not depend on the chart

Two charts at the same point have the intersection of their images as a common refinement, which
is affine as `X` is separated.  Along a refinement the equations of the graphs agree up to a unit
and lattices in a band correspond, so whether the lattice of a trivialised torsor lies in a band,
and then its twist coordinates, do not depend on the chart.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.exists_common_refinement`
* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.inBand_lattice_iff`
* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.coords_lattice_eq`
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {S K : Type*} [CommRing S] [CommRing K] [Algebra S K] {f f' : S} {n N : ℕ}
  {Λ : Submodule S (Fin n → K)}

/-- Bands only depend on the element up to a unit. -/
theorem InBand.of_associated (h : InBand f N Λ) (hf : Associated f f') : InBand f' N Λ := by
  obtain ⟨z, rfl⟩ := hf
  refine ⟨fun s => ?_, fun w hw i => ?_⟩
  · simpa only [mul_pow, mul_assoc] using h.lower fun i => (z : S) ^ N * s i
  · rw [mul_pow, map_mul, mul_comm (algebraMap S K (f ^ N)), mul_assoc]
    exact mul_mem ⟨_, rfl⟩ (h.upper hw i)

end HopfAlgebra

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open BeilinsonDrinfeldGrassmannian (IsChartChange ExtendsSections IsGraphChart twistMap)
open HopfAlgebra (InBand)

namespace AlgebraicGeometry

/-- An open immersion of affine schemes is given by a flat ring map. -/
theorem flat_of_isOpenImmersion {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] : φ.Flat := by
  have h : Flat (Spec.map (CommRingCat.ofHom φ)) := inferInstance
  rwa [HasRingHomProperty.Spec_iff (P := @Flat)] at h

/-- An open immersion of affine schemes is given by a ring epimorphism. -/
theorem isEpi_of_isOpenImmersion {S S' : Type u} [CommRing S] [CommRing S'] [Algebra S S']
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S S')))] : Algebra.IsEpi S S' :=
  CommRingCat.epi_iff_epi.1 ⟨fun g g' h => Spec.map_injective <| by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap S S'))), ← Spec.map_comp, h,
      Spec.map_comp]⟩

namespace BeilinsonDrinfeld.Chart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {I : Type u} [Finite I] {R : Type u} [CommRing R] [Algebra k R] {𝒲 : ChartFamily X}
  {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}

/-- An `R`-algebra map composed with a chart map. -/
theorem algHom_comp_chartMap {A S S' : Type u} [CommRing A] [Algebra k A] [CommRing S]
    [Algebra k S] [Algebra R S] [IsScalarTower k R S] [CommRing S'] [Algebra k S'] [Algebra R S']
    [IsScalarTower k R S'] (w : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) (a : A →ₐ[k] S)
    (φ : S →ₐ[R] S') :
    algHomEquivSpec (φ.restrictScalars k) ≫ chartMap R w a =
      chartMap R w ((φ.restrictScalars k).comp a) := by
  have h : (φ.restrictScalars k).comp (IsScalarTower.toAlgHom k R S) =
      IsScalarTower.toAlgHom k R S' := AlgHom.ext φ.commutes
  apply CartesianMonoidalCategory.hom_ext
  · simp [chartMap, algHomEquivSpec_comp]
  · simp [chartMap, ← algHomEquivSpec_comp, h]

omit [Finite I] [Algebra k R] in
/-- Sections that restrict to sections extend their list. -/
theorem extendsSections_map {S S' : Type u} [CommRing S] [Algebra R S] [CommRing S']
    [Algebra R S'] [Algebra S S'] {σ : I → S →ₐ[R] R} {σ' : I → S' →ₐ[R] R}
    (h : ∀ i a, σ' i (algebraMap S S' a) = σ i a) (l : List I) :
    ExtendsSections (l.map σ) (l.map σ') := by
  rw [ExtendsSections, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun i _ => h i

/-- A chart restricted to an affine open through which its sections factor. -/
def refinement (C : Chart 𝒲 x) {S' : Type u} [CommRing S'] [Algebra k S'] [Algebra R S']
    [IsScalarTower k R S'] (φ : C.S →ₐ[R] S')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))]
    (σ : I → S' →ₐ[R] R) (hσ : ∀ i, (σ i).comp φ = C.σ i) : Chart 𝒲 x where
  h := C.h
  S := S'
  a := (φ.restrictScalars k).comp C.a
  σ := σ
  isPointChart := by
    refine ⟨?_, fun i => ?_⟩
    · have := C.isPointChart.isOpenImmersion
      have h₁ : IsOpenImmersion (algHomEquivSpec (φ.restrictScalars k)).left :=
        inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)))
      rw [← algHom_comp_chartMap (𝒲.w C.h) C.a φ, Over.comp_left]
      infer_instance
    · rw [C.isPointChart.coord_eq, ← AlgHom.comp_assoc, ← hσ i]
      rfl
  isGraphChart := by
    let _ : Algebra C.S S' := φ.toRingHom.toAlgebra
    have : IsScalarTower R C.S S' := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C.S S'))) := ‹_›
    have : Module.Flat C.S S' := RingHom.flat_algebraMap_iff.1 (flat_of_isOpenImmersion _)
    have := isEpi_of_isOpenImmersion (S := C.S) (S' := S')
    exact C.isGraphChart_coordinate.map
      (extendsSections_map (σ := C.σ) (σ' := σ) (fun i a => AlgHom.congr_fun (hσ i) a) _)

/-- **Two charts at a point have a common refinement.** -/
theorem exists_common_refinement [IsSeparated X.hom] (C C₂ : Chart 𝒲 x) :
    ∃ (C' : Chart 𝒲 x) (φ : C.S →ₐ[R] C'.S) (φ₂ : C₂.S →ₐ[R] C'.S),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₂.toRingHom)) ∧
      (∀ i, (C'.σ i).comp φ = C.σ i) ∧ (∀ i, (C'.σ i).comp φ₂ = C₂.σ i) ∧
      chartMap R (𝒲.w C.h) ((φ.restrictScalars k).comp C.a) = chartMap R (𝒲.w C'.h) C'.a ∧
      chartMap R (𝒲.w C₂.h) ((φ₂.restrictScalars k).comp C₂.a) =
        chartMap R (𝒲.w C'.h) C'.a := by
  let T := (Spec (.of R)).asOver (Spec (CommRingCat.of k))
  let j : Spec (CommRingCat.of C.S) ⟶ (X ⊗ T).left := (chartMap R (𝒲.w C.h) C.a).left
  let j₂ : Spec (CommRingCat.of C₂.S) ⟶ (X ⊗ T).left :=
    (chartMap R (𝒲.w C₂.h) C₂.a).left
  have : IsOpenImmersion j := C.isPointChart.isOpenImmersion
  have : IsOpenImmersion j₂ := C₂.isPointChart.isOpenImmersion
  have hsep : IsSeparated (X ⊗ T).hom := by
    have : IsSeparated T.hom := inferInstanceAs (IsSeparated (Spec.map _))
    show IsSeparated (pullback.fst X.hom T.hom ≫ X.hom)
    infer_instance
  have haff : IsAffineHom j :=
    MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) j (X ⊗ T).hom hsep
      ((show j ≫ (X ⊗ T).hom = Spec.map _ from Over.w (chartMap R (𝒲.w C.h) C.a)).symm ▸
        isAffineHom_of_isAffine _)
  let P := pullback j j₂
  let ι := P.isoSpec
  let f : CommRingCat.of C.S ⟶ Γ(P, ⊤) := Spec.preimage (ι.inv ≫ pullback.fst j j₂)
  let f₂ : CommRingCat.of C₂.S ⟶ Γ(P, ⊤) := Spec.preimage (ι.inv ≫ pullback.snd j j₂)
  have hf : Spec.map f = ι.inv ≫ pullback.fst j j₂ := Spec.map_preimage _
  have hf₂ : Spec.map f₂ = ι.inv ≫ pullback.snd j j₂ := Spec.map_preimage _
  have himm : IsOpenImmersion (Spec.map f) := hf ▸ inferInstance
  have himm₂ : IsOpenImmersion (Spec.map f₂) := hf₂ ▸ inferInstance
  have heq : Spec.map f ≫ j = Spec.map f₂ ≫ j₂ := by
    rw [hf, hf₂, Category.assoc, Category.assoc, pullback.condition]
  -- the two structures over `R` on the functions of the intersection agree
  let S' : Type u := Γ(P, ⊤)
  let _ : Algebra R S' := (f.hom.comp (algebraMap R C.S)).toAlgebra
  let _ : Algebra k S' := ((algebraMap R S').comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S' := IsScalarTower.of_algebraMap_eq' rfl
  let p : (X ⊗ T).left ⟶ Spec (CommRingCat.of R) := (snd X T).left
  have hsnd : ∀ C₀ : Chart 𝒲 x, (chartMap R (𝒲.w C₀.h) C₀.a).left ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap R C₀.S)) := fun C₀ =>
    congrArg CommaMorphism.left
      (lift_snd (algHomEquivSpec C₀.a ≫ 𝒲.w C₀.h)
        (algHomEquivSpec (IsScalarTower.toAlgHom k R C₀.S)))
  have hR : f₂.hom.comp (algebraMap R C₂.S) = algebraMap R S' := by
    have := congrArg (· ≫ p) heq
    simp only [Category.assoc] at this
    rw [show j ≫ p = _ from hsnd C, show j₂ ≫ p = _ from hsnd C₂,
      ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let φ : C.S →ₐ[R] S' := ⟨f.hom, fun _ => rfl⟩
  let φ₂ : C₂.S →ₐ[R] S' := ⟨f₂.hom, fun r => RingHom.congr_fun hR r⟩
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) := himm
  -- the graphs lie in the intersection
  have hgr : ∀ i, Spec.map (CommRingCat.ofHom (C.σ i).toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom (C₂.σ i).toRingHom) ≫ j₂ := fun i =>
    (congrArg CommaMorphism.left (C.isPointChart.graph_eq i)).symm.trans
      (congrArg CommaMorphism.left (C₂.isPointChart.graph_eq i))
  let g : ∀ i, Γ(P, ⊤) ⟶ CommRingCat.of R := fun i =>
    Spec.preimage (pullback.lift _ _ (hgr i) ≫ ι.hom)
  have hg : ∀ i, f ≫ g i = CommRingCat.ofHom (C.σ i).toRingHom := fun i => Spec.map_injective (by
    rw [Spec.map_comp, hf, Spec.map_preimage, Category.assoc, ι.hom_inv_id_assoc,
      pullback.lift_fst])
  have hg₂ : ∀ i, f₂ ≫ g i = CommRingCat.ofHom (C₂.σ i).toRingHom := fun i =>
    Spec.map_injective (by
      rw [Spec.map_comp, hf₂, Spec.map_preimage, Category.assoc, ι.hom_inv_id_assoc,
        pullback.lift_snd])
  let σ : I → S' →ₐ[R] R := fun i => ⟨(g i).hom, fun r =>
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (hg i)) (algebraMap R C.S r)).trans
      ((C.σ i).commutes r)⟩
  have hσ : ∀ i, (σ i).comp φ = C.σ i := fun i => AlgHom.ext fun a =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (hg i)) a
  have hw₂ : chartMap R (𝒲.w C₂.h) ((φ₂.restrictScalars k).comp C₂.a) =
      chartMap R (𝒲.w C.h) ((φ.restrictScalars k).comp C.a) := by
    rw [← algHom_comp_chartMap, ← algHom_comp_chartMap]
    exact Over.OverMorphism.ext heq.symm
  exact ⟨C.refinement φ σ hσ, φ, φ₂, himm, himm₂, hσ, fun i => AlgHom.ext fun a =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (hg₂ i)) a, rfl, hw₂⟩

section Refinement

variable {C C' : Chart 𝒲 x} (φ : C.S →ₐ[R] C'.S)
  (hσ : ∀ i, (C'.σ i).comp φ = C.σ i)

include hσ in
/-- Along a refinement the equation of the graphs changes by a unit. -/
theorem associated_map_eqn [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))] :
    Associated (φ C.eqn) C'.eqn := by
  let _ : Algebra C.S C'.S := φ.toRingHom.toAlgebra
  have : IsScalarTower R C.S C'.S := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C.S C'.S))) := ‹_›
  have : Module.Flat C.S C'.S := RingHom.flat_algebraMap_iff.1 (flat_of_isOpenImmersion _)
  have := isEpi_of_isOpenImmersion (S := C.S) (S' := C'.S)
  have hl : ExtendsSections C.sections C'.sections :=
    extendsSections_map (σ := C.σ) (σ' := C'.σ) (fun i a => AlgHom.congr_fun (hσ i) a) _
  have hspan := (C.isGraphChart_coordinate.map hl).span_eq_prod_ker
  rw [BeilinsonDrinfeldGrassmannian.aeval_graphPoly_extend hl,
    ← C'.isGraphChart_coordinate.span_eq_prod_ker] at hspan
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hspan ▸ Ideal.mem_span_singleton_self _ :
    φ C.eqn ∈ Ideal.span {C'.eqn})
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hspan.symm ▸ Ideal.mem_span_singleton_self _ :
    C'.eqn ∈ Ideal.span {φ C.eqn})
  have h1 : 1 - d * c = 0 := C'.isBandDivisor.regular _ (by linear_combination -hd - d * hc)
  have hu : IsUnit d := IsUnit.of_mul_eq_one c (sub_eq_zero.1 h1).symm
  exact ⟨hu.unit, (mul_comm _ _).trans hd⟩

variable [IsSeparated X.hom] [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))]
  (hw : chartMap R (𝒲.w C.h) ((φ.restrictScalars k).comp C.a) = chartMap R (𝒲.w C'.h) C'.a)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  (𝔐 : HopfAlgebra.MatrixModel k H)
  (cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
    (openInclusion (offGraphs x))) {m : ℕ}

include hσ hw in
/-- Along a refinement the lattices in a band and their twist coordinates correspond. -/
theorem inBand_coords_lattice_refinement :
    (InBand C'.eqn m (C'.lattice 𝔐 cls) ↔ InBand C.eqn m (C.lattice 𝔐 cls)) ∧
    (InBand C.eqn m (C.lattice 𝔐 cls) → ∀ {M L : ℕ} {s : ∀ h, Fin M → 𝒲.A h}, 𝒲.IsTwist L s →
      C'.coords s m (C'.lattice 𝔐 cls) = C.coords s m (C.lattice 𝔐 cls)) := by
  let _ : Algebra C.S C'.S := φ.toRingHom.toAlgebra
  have : IsScalarTower R C.S C'.S := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C.S C'.S))) := ‹_›
  have : Module.Flat C.S C'.S := RingHom.flat_algebraMap_iff.1 (flat_of_isOpenImmersion _)
  have := isEpi_of_isOpenImmersion (S := C.S) (S' := C'.S)
  have hl : ExtendsSections C.sections C'.sections :=
    extendsSections_map (σ := C.σ) (σ' := C'.σ) (fun i a => AlgHom.congr_fun (hσ i) a) _
  have hc : IsChartChange C'.S C.eqn := C.isGraphChart_coordinate.isChartChange hl
  have hass : Associated (algebraMap C.S C'.S C.eqn) C'.eqn := associated_map_eqn φ hσ
  have hloc : IsLocalization.Away (algebraMap C.S C'.S C.eqn) C'.K :=
    IsLocalization.Away.of_associated hass.symm
  -- the map of the functions outside the graphs
  have hx : algHomEquivSpec (AlgHom.id k R) ≫ x = x := by rw [algHomEquivSpec_id, Category.id_comp]
  have hsq : algHomEquivSpec (φ.restrictScalars k) ≫ chartMap R (𝒲.w C.h) C.a =
      chartMap R (𝒲.w C'.h) C'.a ≫ X ◁ algHomEquivSpec (AlgHom.id k R) := by
    rw [algHom_comp_chartMap, hw, algHomEquivSpec_id, whiskerLeft_id, Category.comp_id]
  obtain ⟨Φ, hΦ⟩ := C.exists_outsideMap hx hsq
  have hΦ' : ∀ t, Φ (algebraMap C.S C.K t) = algebraMap C'.S C'.K (algebraMap C.S C'.S t) := hΦ
  have hlat : C'.lattice 𝔐 cls = HopfAlgebra.mapLattice C'.S Φ (C.lattice 𝔐 cls) := by
    rw [← C.lattice_pullbackOpen 𝔐 hx hsq hΦ cls, TrivialisedTorsor.Class.pullbackOpen_congr cls
      (show X ◁ algHomEquivSpec (AlgHom.id k R) = 𝟙 _ by rw [algHomEquivSpec_id, whiskerLeft_id]),
      TrivialisedTorsor.Class.pullbackOpen_id]
  rw [hlat]
  obtain ⟨N, hN⟩ := HopfAlgebra.IsFrameLattice.exists_inBand C.eqn (C.isFrameLattice_lattice 𝔐 cls)
  refine ⟨⟨fun h => (hc.inBand_mapLattice_iff hΦ' hN).1 (h.of_associated hass.symm),
    fun h => ((hc.inBand_mapLattice_iff hΦ' hN).2 h).of_associated hass⟩,
    fun hm {M L s} hs => ?_⟩
  -- the twist functions change by a unit
  obtain ⟨u, hu, hus⟩ := hs.exists_unit C'.S C'.h C.h C'.a ((φ.restrictScalars k).comp C.a) (by
    have h := congrArg (· ≫ fst X _) hw
    simpa [chartMap] using h.symm)
  obtain ⟨z, hz⟩ := hass.symm
  refine Submodule.ext fun v => ?_
  simp only [coords, BeilinsonDrinfeldGrassmannian.mem_twistSubmodule, Submodule.mem_comap]
  let t := twistMap R 𝔐.n (fun c : ULift.{u} (Fin M) => C.a (s C.h c.down)) v
  let r : C'.S := u * (z : C'.S) ^ m
  have hr : IsUnit r := hu.mul (z.isUnit.pow m)
  have key : HopfAlgebra.divPow C'.K C'.eqn 𝔐.n m
      (twistMap R 𝔐.n (fun c : ULift.{u} (Fin M) => C'.a (s C'.h c.down)) v) =
      r • (Φ ∘ HopfAlgebra.divPow C.K C.eqn 𝔐.n m t) := funext fun i => by
    refine (HopfAlgebra.isUnit_algebraMap_pow C'.eqn m).mul_left_cancel ?_
    rw [HopfAlgebra.pow_mul_divPow, Pi.smul_apply, Algebra.smul_def, ← mul_assoc, ← map_mul,
      show C'.eqn ^ m * r = u * algebraMap C.S C'.S (C.eqn ^ m) by
        rw [map_pow, ← hz, mul_pow]; ring,
      map_mul, mul_assoc, Function.comp_apply, ← hΦ', ← map_mul Φ, HopfAlgebra.pow_mul_divPow,
      hΦ', ← map_mul]
    congr 1
    show _ = u * φ (t i)
    simp [t, BeilinsonDrinfeldGrassmannian.twistMap_apply, hus, Finset.mul_sum]
  rw [key, Submodule.smul_mem_iff_of_isUnit _ hr]
  exact ⟨hc.mem_of_comp_mem hΦ' hm, fun h => HopfAlgebra.comp_mem_mapLattice Φ h⟩

end Refinement

variable [IsSeparated X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {𝔐 : HopfAlgebra.MatrixModel k H}
  {cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
    (openInclusion (offGraphs x))} {m : ℕ} (C C₂ : Chart 𝒲 x)

/-- **Bands do not depend on the chart.** -/
theorem inBand_lattice_iff :
    InBand C₂.eqn m (C₂.lattice 𝔐 cls) ↔ InBand C.eqn m (C.lattice 𝔐 cls) := by
  obtain ⟨C', φ, φ₂, h, h₂, hσ, hσ₂, hw, hw₂⟩ := C.exists_common_refinement C₂
  exact (inBand_coords_lattice_refinement φ₂ hσ₂ hw₂ 𝔐 cls).1.symm.trans
    (inBand_coords_lattice_refinement φ hσ hw 𝔐 cls).1

variable {C} in
/-- **Twist coordinates of a lattice in a band do not depend on the chart.** -/
theorem coords_lattice_eq {M L : ℕ} {s : ∀ h, Fin M → 𝒲.A h} (hs : 𝒲.IsTwist L s)
    (hm : InBand C.eqn m (C.lattice 𝔐 cls)) :
    C₂.coords s m (C₂.lattice 𝔐 cls) = C.coords s m (C.lattice 𝔐 cls) := by
  obtain ⟨C', φ, φ₂, h, h₂, hσ, hσ₂, hw, hw₂⟩ := C.exists_common_refinement C₂
  exact ((inBand_coords_lattice_refinement φ₂ hσ₂ hw₂ 𝔐 cls).2
      ((C.inBand_lattice_iff C₂).2 hm) hs).symm.trans
    ((inBand_coords_lattice_refinement φ hσ hw 𝔐 cls).2 hm hs)

end BeilinsonDrinfeld.Chart

end AlgebraicGeometry
