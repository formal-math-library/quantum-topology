import Canon.AlgebraicTopology.Spectrum.SpaceTensor
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Slice
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension

/-!
# The sphere spectrum acts on every spectrum

Let `S` be the sphere spectrum over `U`, `Z` a spectrum over `E` and `i : U → E` a linear isometry.
For `L ⊆ E` orthogonal to the image of `i`, a point `z` of `Z(L)` and a point `x` of `S(V)` there is
a product `z x` in `Z(L + iV)`. It is the value at `x` of the only map of spectra from `S` to the
slice `V ↦ Z(L + iV)` that takes the points `v ∈ S^V` to `z + i v`.

## Main definitions

* `ComplementaryLemmas.Sphere.sphere`: the sphere spectrum.
* `ComplementaryLemmas.Sphere.actHom`: the map of spectra `x ↦ z x`.
-/

universe u

open CategoryTheory CoordinateFree
open FoundationalLemmas.SphereLSpectrum (allLevels spherePrespectrum)

noncomputable section

namespace ComplementaryLemmas.Sphere

variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

variable (U) in
/-- The sphere spectrum over `U`, the spectrification of `V ↦ S^V`. -/
abbrev sphere : Spectrum.{u, u} (allLevels U) :=
  Prespectrum.spectrification (spherePrespectrum (allLevels U))

/-- The point of the sphere spectrum at level `V` that a vector `v` of `V` gives. -/
def point (V : allLevels U) (v : V.1) : (sphere U).obj.space V :=
  (spherePrespectrum (allLevels U)).toSpectrification.map V (OnePoint.some v)

theorem structureMap_point {V W : allLevels U} (h : V.1 ≤ W.1) (v : V.1) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    (sphere U).obj.structureMap V W h (point V v, OnePoint.some a) =
      point W ⟨(v : U) + a, add_mem (h v.2) a.2.1⟩ :=
  ((spherePrespectrum (allLevels U)).toSpectrification.map_structureMap V W h
    (OnePoint.some v, OnePoint.some a)).symm

/-- Maps of spectra out of the sphere spectrum are determined by the points of vectors. -/
theorem hom_ext {Y : Spectrum.{u, u} (allLevels U)} {f g : sphere U ⟶ Y}
    (h : ∀ V v, f.hom.map V (point V v) = g.hom.map V (point V v)) : f = g := by
  refine Prespectrum.spectrification_hom_ext (Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext fun v => ?_))
  induction v using OnePoint.rec with
  | infty => exact (Prespectrum.Hom.map_base _ V).trans (Prespectrum.Hom.map_base _ V).symm
  | coe v => exact h V v

variable {L : allLevels E} {i : U →ₗᵢ[ℝ] E} (hL : ∀ a, i a ∈ L.1ᗮ)
  {Z Z' : Spectrum.{u, u} (allLevels E)}

/-- The maps `S^V → Z(L + iV)`, `v ↦ z + i v`. -/
def actFamily (z : Z.obj.space L) : spherePrespectrum (allLevels U) ⟶ (slice hL Z).obj where
  map V := (Z.obj.structureMap L (addLevel L i V) le_sup_left).comp
    ((ContinuousMap.const _ z).prodMk
      ⟨(restrictHomeomorph i V.1 _ (mem_complement_left hL V)).onePointCongr,
        (restrictHomeomorph i V.1 _ (mem_complement_left hL V)).onePointCongr.continuous⟩)
  map_base _ := Z.obj.structureMap_infty _ _ _ z
  map_structureMap V W h p := by
    obtain ⟨v, a⟩ := p
    change OnePoint V.1 at v
    induction a using OnePoint.rec with
    | infty =>
      have e := (spherePrespectrum (allLevels U)).structureMap_infty V W h v
      exact (congrArg _ e).trans ((Z.obj.structureMap_infty _ _ _ z).trans
        ((slice hL Z).obj.structureMap_infty V W h _).symm)
    | coe a =>
      induction v using OnePoint.rec with
      | infty =>
        have e := (spherePrespectrum (allLevels U)).structureMap_base V W h (OnePoint.some a)
        refine (congrArg _ e).trans ((Z.obj.structureMap_infty _ _ _ z).trans (Eq.symm ?_))
        exact (congrArg (fun y => (slice hL Z).obj.structureMap V W h (y, OnePoint.some a))
          (Z.obj.structureMap_infty _ _ _ z)).trans ((slice hL Z).obj.structureMap_base _ _ _ _)
      | coe v =>
        refine Eq.trans ?_ (Z.obj.structureMap_trans _ _ _ _ _ _ _ _).symm
        exact congrArg (fun c => Z.obj.structureMap _ _ _ (z, OnePoint.some c))
          (Subtype.ext (i.map_add _ _))

/-- The map of spectra `x ↦ z x` from the sphere spectrum to the slice. -/
def actHom (z : Z.obj.space L) : sphere U ⟶ slice hL Z :=
  Prespectrum.descend (actFamily hL z)

theorem actHom_point (z : Z.obj.space L) (V : allLevels U) (v : V.1) :
    (actHom hL z).hom.map V (point V v) = Z.obj.structureMap L (addLevel L i V) le_sup_left
      (z, OnePoint.some ⟨i v, (mem_complement_left hL V _).2 ⟨v, v.2, rfl⟩⟩) :=
  congrArg (fun f : spherePrespectrum (allLevels U) ⟶ (slice hL Z).obj =>
    f.map V (OnePoint.some v)) (Prespectrum.toSpectrification_descend (actFamily hL z))

/-- The base point of `Z` times a point is the base point. -/
theorem actHom_base (V : allLevels U) (x : (sphere U).obj.space V) :
    (actHom hL (Z.obj.base L)).hom.map V x = Z.obj.base _ := by
  have h : actHom hL (Z.obj.base L) = ObjectProperty.homMk (Prespectrum.constHom _ _) :=
    hom_ext fun V v => (actHom_point hL _ V v).trans (Z.obj.structureMap_base _ _ _ _)
  exact congrArg (fun f : sphere U ⟶ slice hL Z => f.hom.map V x) h

/-- `z (x + a) = z x + i a`. -/
theorem actHom_structureMap (z : Z.obj.space L) {V W : allLevels U} (h : V.1 ≤ W.1)
    (x : (sphere U).obj.space V) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    (actHom hL z).hom.map W ((sphere U).obj.structureMap V W h (x, OnePoint.some a)) =
      Z.obj.structureMap _ _ (addLevel_mono le_rfl i h) ((actHom hL z).hom.map V x,
        OnePoint.some ⟨i a, (mem_complement hL V W _).2 ⟨a, a.2, rfl⟩⟩) :=
  (actHom hL z).hom.map_structureMap V W h (x, OnePoint.some a)

/-- `(z + b) x = z x + b`. -/
theorem actHom_shift {L' : allLevels E} (hL' : ∀ a, i a ∈ L'.1ᗮ) (h : L.1 ≤ L'.1)
    (z : Z.obj.space L) (b : ↥(L'.1 ⊓ L.1ᗮ)) (V : allLevels U) (x : (sphere U).obj.space V) :
    (actHom hL' (Z.obj.structureMap L L' h (z, OnePoint.some b))).hom.map V x =
      Z.obj.structureMap _ _ (addLevel_mono h i le_rfl) ((actHom hL z).hom.map V x,
        OnePoint.some ⟨b, shift_mem hL' b V⟩) := by
  suffices e : actHom hL' (Z.obj.structureMap L L' h (z, OnePoint.some b)) =
      actHom hL z ≫ sliceShift hL Z hL' h b from
    congrArg (fun f : sphere U ⟶ slice hL' Z => f.hom.map V x) e
  refine hom_ext fun V v => (actHom_point hL' _ V v).trans (Eq.trans ?_
    (congrArg ((sliceShift hL Z hL' h b).hom.map V) (actHom_point hL z V v)).symm)
  refine (Z.obj.structureMap_trans _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (Z.obj.structureMap_trans _ _ _ _ _ _ _ _).symm)
  exact congrArg (fun c => Z.obj.structureMap _ _ _ (z, OnePoint.some c))
    (Subtype.ext (add_comm _ _))

/-- `f(z x) = f(z) x` for a map of spectra `f`. -/
theorem map_actHom (f : Z ⟶ Z') (z : Z.obj.space L) (V : allLevels U)
    (x : (sphere U).obj.space V) :
    f.hom.map _ ((actHom hL z).hom.map V x) = (actHom hL (f.hom.map L z)).hom.map V x := by
  suffices e : actHom hL z ≫ sliceMap hL f = actHom hL (f.hom.map L z) from
    congrArg (fun g : sphere U ⟶ slice hL Z' => g.hom.map V x) e
  exact hom_ext fun V v => (congrArg ((sliceMap hL f).hom.map V) (actHom_point hL z V v)).trans
    ((f.hom.map_structureMap _ _ _ _).trans (actHom_point hL _ V v).symm)

section Families

variable (Z) (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- The spectrum of families of points of `Z` over `P`. -/
abbrev families : Spectrum.{u, u} (allLevels E) :=
  ⟨Z.obj.cotensor P, Prespectrum.isSpectrum_cotensor P Z.property⟩

variable {P}

/-- The value of a family at a point. -/
def evalAt (p : P) : families Z P ⟶ Z :=
  ObjectProperty.homMk ⟨fun V => ⟨fun q : C(P, Z.obj.space V) => q p,
    continuous_eval_const (F := C(P, Z.obj.space V)) p⟩, fun _ => rfl, fun _ _ _ _ => rfl⟩

variable {Z}

/-- The product is continuous along compact Hausdorff spaces. -/
theorem continuous_actHom (z : C(P, Z.obj.space L)) {V : allLevels U}
    (x : C(P, (sphere U).obj.space V)) : Continuous fun p => (actHom hL (z p)).hom.map V (x p) := by
  let g : C(P, C(P, Z.obj.space (addLevel L i V))) :=
    ((actHom hL (Z := families Z P) z).hom.map V).comp x
  exact (continuous_eval.comp (g.continuous.prodMk continuous_id)).congr fun p =>
    map_actHom hL (evalAt Z p) (Z := families Z P) z V (x p)

end Families

end ComplementaryLemmas.Sphere
