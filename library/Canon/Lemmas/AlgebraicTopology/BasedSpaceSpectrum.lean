/-
Based spaces as spectra over the zero inner product space.
-/
import Canon.AlgebraicTopology.Spectrum.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Based spaces as spectra over the zero inner product space

Over the inner product space `ℝ⁰` there is one indexing space, the spheres `S^{W - V}` have two
points, and a spectrum is a based space: `CoordinateFree.Spectrum.ofBasedSpace Z z` is the
spectrum with the space `Z` on its level and the identification `Z ∧ S⁰ = Z` as structure map.

* `CoordinateFree.Spectrum.continuous_hom_map`, `CoordinateFree.Spectrum.continuous_hom_apply`:
  the map on a level, and its value at a point, depend continuously on the map of spectra.
* `CoordinateFree.Spectrum.ofBasedSpace`, `CoordinateFree.Spectrum.ofBasedMap`: the spectrum of
  a based space and the map of spectra of a based map, with `zeroSpace_hom_ext`.
* `CoordinateFree.Spectrum.eq_of_continuous`: a family of maps into a spectrum with discrete
  levels, continuous over the unit interval, is constant.
* `CoordinateFree.Spectrum.swapMap`, `CoordinateFree.Spectrum.signOf`: the swap of the points
  `1`, `2` of the based set `{0, 1, 2}` and the sign of a based injective self-map of that set.
* `CoordinateFree.Spectrum.half`, `CoordinateFree.Spectrum.flipMap`,
  `CoordinateFree.Spectrum.shrinkMap`: the middle of the unit interval, the flip `r ↦ 1 - r`
  about it, and the contraction of the interval to it, whose map of spectra depends
  continuously on the time (`continuous_ofBasedMap_shrinkMap`).
-/

noncomputable section

namespace CoordinateFree.Spectrum

open CategoryTheory OnePoint

section Apply

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The map on a level depends continuously on the map of spectra. -/
theorem continuous_hom_map {X Y : Spectrum.{u, v} A} (V : A) :
    Continuous fun f : X ⟶ Y => f.hom.map V :=
  (continuous_apply V).comp (continuous_induced_dom.comp continuous_induced_dom)

/-- The value of a map of spectra at a point of a level depends continuously on the map. -/
theorem continuous_hom_apply {X Y : Spectrum.{u, v} A} (V : A) (x : X.obj.space V) :
    Continuous fun f : X ⟶ Y => f.hom.map V x :=
  (continuous_eval_const x).comp (continuous_hom_map V)

end Apply

/-- The zero inner product space `ℝ⁰`. -/
abbrev ZeroSpace : Type :=
  EuclideanSpace ℝ (Fin 0)

/-- The space `ℝ⁰` has one point. -/
theorem subsingleton_zeroSpace : Subsingleton ZeroSpace :=
  ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

/-- The space `ℝ⁰` has one indexing space. -/
theorem zeroSpace_index_eq (V W : (IndexingSet.univ : IndexingSet ZeroSpace)) : V = W :=
  have := subsingleton_zeroSpace
  Subtype.ext ((Submodule.eq_bot_of_subsingleton : V.1 = ⊥).trans
    (Submodule.eq_bot_of_subsingleton : W.1 = ⊥).symm)

/-- The indexing space of `ℝ⁰`, the zero subspace. -/
def zeroIdx : (IndexingSet.univ : IndexingSet ZeroSpace) :=
  ⟨⊥, inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ ZeroSpace))⟩

/-- A sphere `S^{W - V}` over `ℝ⁰` has two points and is discrete. -/
theorem discreteTopology_zeroSpace_sphere (V W : Submodule ℝ ZeroSpace) :
    DiscreteTopology (OnePoint ↥(W ⊓ Vᗮ)) := by
  have := subsingleton_zeroSpace
  have : Finite (OnePoint ↥(W ⊓ Vᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- The prespectrum of a based space `(Z, z)` over `ℝ⁰`: the space `Z` on the level, with the
identification `Z ∧ S⁰ = Z` as structure map. -/
abbrev _root_.CoordinateFree.Prespectrum.ofBasedSpace (Z : Type) [TopologicalSpace Z] (z : Z) :
    Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet ZeroSpace) where
  space _ := Z
  base _ := z
  structureMap V W _ := ⟨fun p => p.2.elim z fun _ => p.1,
    haveI := discreteTopology_zeroSpace_sphere V.1 W.1
    continuous_prod_of_discrete_right.2 fun o => by
      induction o using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- Over `ℝ⁰` every prespectrum is a spectrum: the map `X_V → Ω⁰ X_V` adjoint to the structure
map is a homeomorphism. -/
theorem isSpectrum_of_zeroSpace
    (X : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet ZeroSpace)) :
    Prespectrum.IsSpectrum X := fun V W h => by
  have := subsingleton_zeroSpace
  obtain rfl : V = W := zeroSpace_index_eq V W
  let e : X.space V ≃ₜ
      ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- The spectrum of a based space `(Z, z)` over `ℝ⁰`. -/
abbrev ofBasedSpace (Z : Type) [TopologicalSpace Z] (z : Z) :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet ZeroSpace) :=
  ⟨Prespectrum.ofBasedSpace Z z, isSpectrum_of_zeroSpace _⟩

/-- Maps of spectra over `ℝ⁰` agree once they agree at every point of the level. -/
theorem zeroSpace_hom_ext {X Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet ZeroSpace)}
    {f g : X ⟶ Y} (h : ∀ x, f.hom.map zeroIdx x = g.hom.map zeroIdx x) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => by
    obtain rfl := zeroSpace_index_eq zeroIdx V
    exact ContinuousMap.ext h))

section BasedMap

variable {Z Z' Z'' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace Z'']
  {z : Z} {z' : Z'} {z'' : Z''}

/-- The map of spectra of a based map `φ : (Z, z) → (Z', z')`: the map `φ` on the level. -/
def ofBasedMap (φ : C(Z, Z')) (hφ : φ z = z') : ofBasedSpace Z z ⟶ ofBasedSpace Z' z' :=
  ObjectProperty.homMk
    { map := fun _ => φ
      map_base := fun _ => hφ
      map_structureMap := fun V W h p => by
        obtain ⟨_, o⟩ := p
        induction o using OnePoint.rec with
        | infty => exact hφ
        | coe _ => rfl }

/-- The map of spectra of a based map `φ` is `φ` on the level. -/
theorem ofBasedMap_apply (φ : C(Z, Z')) (hφ : φ z = z')
    (V : (IndexingSet.univ : IndexingSet ZeroSpace)) (x : Z) :
    (ofBasedMap φ hφ).hom.map V x = φ x :=
  rfl

/-- The map of spectra of a composite of based maps is the composite. -/
theorem ofBasedMap_comp (φ : C(Z, Z')) (hφ : φ z = z') (ψ : C(Z', Z'')) (hψ : ψ z' = z'') :
    ofBasedMap φ hφ ≫ ofBasedMap ψ hψ = ofBasedMap (ψ.comp φ) ((congrArg ψ hφ).trans hψ) :=
  zeroSpace_hom_ext fun _ => rfl

/-- The map of spectra of the identity is the identity. -/
theorem ofBasedMap_id : ofBasedMap (ContinuousMap.id Z) rfl = 𝟙 (ofBasedSpace Z z) :=
  zeroSpace_hom_ext fun _ => rfl

end BasedMap

/-- A family of maps of spectra over `ℝ⁰` into a spectrum with a discrete level, indexed by the
unit interval and continuous on the level, is constant: its two ends are equal. -/
theorem eq_of_continuous {X Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet ZeroSpace)}
    [DiscreteTopology (Y.obj.space zeroIdx)] (h : unitInterval → (X ⟶ Y))
    (hc : Continuous fun p : unitInterval × X.obj.space zeroIdx => (h p.1).hom.map zeroIdx p.2) :
    h 0 = h 1 :=
  zeroSpace_hom_ext fun x =>
    PreconnectedSpace.constant inferInstance
      (hc.comp (Continuous.prodMk continuous_id (continuous_const (y := x))))
      (x := 0) (y := 1)

/-! ### The based set `{0, 1, 2}` -/

/-- The swap of the points `1` and `2` of the based set `{0, 1, 2}`, which fixes the base point
`0`. -/
def swapMap : C(Fin 3, Fin 3) :=
  ⟨Equiv.swap 1 2, continuous_of_discreteTopology⟩

/-- The swap fixes the base point. -/
theorem swapMap_zero : swapMap 0 = 0 := by
  decide

/-- The swap sends `1` to `2`. -/
theorem swapMap_one : swapMap 1 = 2 := by
  decide

/-- The swap is an involution. -/
theorem swapMap_swapMap (x : Fin 3) : swapMap (swapMap x) = x :=
  Equiv.swap_apply_self 1 2 x

/-- The sign of a self-map of the based set `{0, 1, 2}`: `1` if it fixes the point `1`, else
`-1`. -/
def signOf (φ : Fin 3 → Fin 3) : ℤˣ :=
  if φ 1 = 1 then 1 else -1

/-- The sign of the identity is `1`. -/
theorem signOf_id : signOf id = 1 :=
  if_pos rfl

/-- The sign of the swap is `-1`. -/
theorem signOf_swapMap : signOf swapMap = -1 := by
  decide

/-- On the based injective self-maps of `{0, 1, 2}` the sign is multiplicative. -/
theorem signOf_comp (φ ψ : Fin 3 → Fin 3) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    signOf (φ ∘ ψ) = signOf φ * signOf ψ := by
  have key : ∀ x y w : Fin 3, x ≠ 0 → y ≠ 0 → x ≠ y → w ≠ 0 →
      (if (if w = 1 then x else y) = 1 then (1 : ℤˣ) else -1) =
        (if x = 1 then 1 else -1) * (if w = 1 then 1 else -1) := by
    decide
  have h1 : φ 1 ≠ 0 := fun h => absurd (hφ (h.trans hφ0.symm)) (by decide)
  have h2 : φ 2 ≠ 0 := fun h => absurd (hφ (h.trans hφ0.symm)) (by decide)
  have h12 : φ 1 ≠ φ 2 := fun h => absurd (hφ h) (by decide)
  have h3 : ψ 1 ≠ 0 := fun h => absurd (hψ (h.trans hψ0.symm)) (by decide)
  have h4 : φ (ψ 1) = if ψ 1 = 1 then φ 1 else φ 2 := by
    have h5 : ∀ w : Fin 3, w ≠ 0 → w = 1 ∨ w = 2 := by decide
    rcases h5 (ψ 1) h3 with h | h
    · rw [h, if_pos rfl]
    · rw [h, if_neg (by decide)]
  unfold signOf
  rw [Function.comp_apply, h4]
  exact key (φ 1) (φ 2) (ψ 1) h1 h2 h12 h3

/-- A based injective self-map of `{0, 1, 2}` is the identity or the swap. -/
theorem eq_id_or_eq_swapMap (φ : Fin 3 → Fin 3) (h0 : φ 0 = 0) (hφ : Function.Injective φ) :
    φ = id ∨ φ = swapMap := by
  revert φ
  decide

/-! ### The unit interval, based at its middle -/

/-- The middle `1 / 2` of the unit interval. -/
def half : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The flip `r ↦ 1 - r` of the unit interval. -/
def flipMap : C(unitInterval, unitInterval) :=
  ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- The flip fixes the middle of the interval. -/
theorem flipMap_half : flipMap half = half :=
  Subtype.ext (by
    show 1 - (1 / 2 : ℝ) = 1 / 2
    norm_num)

/-- The flip is an involution. -/
theorem flipMap_flipMap (r : unitInterval) : flipMap (flipMap r) = r :=
  unitInterval.symm_symm r

/-- The flip sends `0` to `1`. -/
theorem flipMap_zero : flipMap 0 = 1 :=
  unitInterval.symm_zero

/-- The contraction of the unit interval to its middle: at the time `t` the map
`r ↦ (1 - t) r + t / 2`. -/
def shrinkMap (t : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun r => ⟨(1 - (t : ℝ)) * r + t * (1 / 2), by
      have h1 := t.2.1
      have h2 := t.2.2
      have h3 := r.2.1
      have h4 := r.2.2
      constructor
      · positivity
      · nlinarith⟩,
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).add continuous_const) _⟩

/-- The contraction fixes the middle of the interval at all times. -/
theorem shrinkMap_half (t : unitInterval) : shrinkMap t half = half :=
  Subtype.ext (by
    show (1 - (t : ℝ)) * (1 / 2) + t * (1 / 2) = 1 / 2
    ring)

/-- At the time `0` the contraction is the identity. -/
theorem shrinkMap_zero (r : unitInterval) : shrinkMap 0 r = r :=
  Subtype.ext (by
    show (1 - (0 : ℝ)) * r + (0 : ℝ) * (1 / 2) = r
    ring)

/-- At the time `1` the contraction is constant at the middle. -/
theorem shrinkMap_one (r : unitInterval) : shrinkMap 1 r = half :=
  Subtype.ext (by
    show (1 - (1 : ℝ)) * r + (1 : ℝ) * (1 / 2) = 1 / 2
    ring)

/-- The contraction is continuous in the time and the point together. -/
theorem continuous_shrinkMap :
    Continuous fun p : unitInterval × unitInterval => shrinkMap p.1 p.2 :=
  Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _

/-- The contraction up to the time `s t` is continuous in `s` and the point together. -/
theorem continuous_shrinkMap_mul (t : unitInterval) :
    Continuous fun p : unitInterval × unitInterval => shrinkMap (p.1 * t) p.2 :=
  continuous_shrinkMap.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)

/-- The map of spectra of the contraction of the interval depends continuously on the time. -/
theorem continuous_ofBasedMap_shrinkMap :
    Continuous fun t : unitInterval =>
      (ofBasedMap (shrinkMap t) (shrinkMap_half t) :
        ofBasedSpace unitInterval half ⟶ ofBasedSpace unitInterval half) :=
  continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun _ =>
    (ContinuousMap.curry ⟨fun p : unitInterval × unitInterval => shrinkMap p.1 p.2,
      continuous_shrinkMap⟩).continuous))

end CoordinateFree.Spectrum

end
