import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps.Restriction
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.RootsOfUnity
import Canon.Lemmas.Links3.Topology.OnePointFamily
import Mathlib.Analysis.Complex.Isometry

/-!
# Levels of orthogonal spectra over representations of the circle

The actions of a group on the spheres `S^{W-T}` of indexing spaces, and for an orthogonal spectrum
`Y` the action of the circle on the level of an indexing space `W` through its action on `W`. The
structure map to the level of a space `V` with complement the plane commutes with it.

## Main definitions

* `ComplementaryLemmas.TransferMaps.sphereAct`: the action on `S^{W-T}`.
* `ComplementaryLemmas.TransferMaps.PlaneExtension`: the spaces `V`, which exist in a complete universe.
* `ComplementaryLemmas.TransferMaps.turnLevel`: the action on the levels of `Y`.
* `ComplementaryLemmas.TransferMaps.planeMap`: the structure map.
-/

open CategoryTheory OrthogonalGSpectrum Topology

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum UnderlyingPrespectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

section Action

variable {G : Type} [Group G] [TopologicalSpace G] {𝒰 : GUniverse G U}

/-- The action of `G` on a universe is continuous. -/
theorem continuous_act_uncurry (𝒰 : GUniverse G U) :
    Continuous fun p : G × U => 𝒰.act p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g, u⟩ => ?_
  have h : Filter.Tendsto (fun p : G × U => dist p.2 u + dist (𝒰.act p.1 u) (𝒰.act g u))
      (𝓝 (g, u)) (𝓝 0) := by
    have h₁ : Continuous fun p : G × U => dist p.2 u + dist (𝒰.act p.1 u) (𝒰.act g u) :=
      (continuous_snd.dist continuous_const).add
        (((𝒰.continuous_act u).comp continuous_fst).dist continuous_const)
    simpa using h₁.tendsto (g, u)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun p =>
    (dist_triangle _ (𝒰.act p.1 u) _).trans_eq (by rw [LinearIsometryEquiv.dist_map])) h)

/-- The action of `g` on the complement `W - T` of an indexing space in another one. -/
def subAct (W T : 𝒰.indexingSet) (g : G) : ↥(W.1 ⊓ T.1ᗮ) ≃ₜ ↥(W.1 ⊓ T.1ᗮ) where
  toFun p := ⟨𝒰.act g p, act_mem_compl g p.2⟩
  invFun p := ⟨𝒰.act g⁻¹ p, act_mem_compl g⁻¹ p.2⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)
  continuous_toFun := ((𝒰.act g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((𝒰.act g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

/-- The action of `g` on the sphere `S^{W-T}`. -/
def sphereAct (W T : 𝒰.indexingSet) (g : G) (p : OnePoint ↥(W.1 ⊓ T.1ᗮ)) :
    OnePoint ↥(W.1 ⊓ T.1ᗮ) :=
  (subAct W T g).onePointCongr p

theorem sphereAct_mul (W T : 𝒰.indexingSet) (g h : G) (p : OnePoint ↥(W.1 ⊓ T.1ᗮ)) :
    sphereAct W T (g * h) p = sphereAct W T g (sphereAct W T h p) := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg OnePoint.some (Subtype.ext (by simp [subAct]))

theorem sphereAct_one (W T : 𝒰.indexingSet) (p : OnePoint ↥(W.1 ⊓ T.1ᗮ)) :
    sphereAct W T 1 p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg OnePoint.some (Subtype.ext (by simp [subAct]))

theorem continuous_sphereAct [CompactSpace G] [ContinuousInv G] (W T : 𝒰.indexingSet) {S : Type*}
    [TopologicalSpace S] {f : S → G} {p : S → OnePoint ↥(W.1 ⊓ T.1ᗮ)} (hf : Continuous f)
    (hp : Continuous p) : Continuous fun x => sphereAct W T (f x) (p x) := by
  have h : Continuous fun p : G × ↥(W.1 ⊓ T.1ᗮ) => subAct W T p.1 p.2 :=
    ((continuous_act_uncurry 𝒰).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have h' : Continuous fun p : G × OnePoint ↥(W.1 ⊓ T.1ᗮ) => sphereAct W T p.1 p.2 :=
    Published3.continuous_onePointCongr_family h
      (h.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))
  exact h'.comp (hf.prodMk hp)

end Action

section Extension

variable {𝒰 : GUniverse Circle U} (s : ℕ+)

/-- An indexing space `V` that contains `W` with complement the plane, on which `z` acts as the
multiplication by `z ^ s`. -/
structure PlaneExtension (W : 𝒰.indexingSet) where
  V : 𝒰.indexingSet
  le : W.1 ≤ V.1
  /-- The coordinate of the complement. -/
  coord : ℂ ≃ₜ ↥(V.1 ⊓ W.1ᗮ)
  act_coord : ∀ (z : Circle) (v : ℂ), 𝒰.act z (coord v) = coord ((z ^ (s : ℕ) : Circle) * v)

/-- In a complete universe every indexing space has such an extension. -/
theorem nonempty_planeExtension (h : 𝒰.IsComplete) (W : 𝒰.indexingSet) :
    Nonempty (PlaneExtension s W) := by
  obtain ⟨f, hf⟩ := h ℂ (rotation.comp (powMonoidHom (s : ℕ))) fun v =>
    show Continuous fun g : Circle => ((g ^ (s : ℕ) : Circle) : ℂ) * v by fun_prop
  have hinv : ∀ g, ∀ v ∈ LinearMap.range f.toLinearMap,
      𝒰.act g v ∈ LinearMap.range f.toLinearMap := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨_, hf g v⟩
  obtain ⟨f', hf', hW⟩ := 𝒰.exists_copy (LinearMap.range f.toLinearMap) W.1 inferInstance W.2.1 hinv
  let e : ℂ →ₗᵢ[ℝ] U := f'.comp f.equivRange.toLinearIsometry
  have he : ∀ (z : Circle) (v : ℂ), 𝒰.act z (e v) = e ((z ^ (s : ℕ) : Circle) * v) := fun z v =>
    (hf' z (f.equivRange v) (f.equivRange ((z ^ (s : ℕ) : Circle) * v)) (hf z v)).symm
  have hR : LinearMap.range e.toLinearMap ≤ W.1ᗮ := by
    rintro _ ⟨v, rfl⟩
    exact hW _
  let V : 𝒰.indexingSet := ⟨LinearMap.range e.toLinearMap ⊔ W.1, by
    have := W.2.1
    infer_instance, fun g x hx => by
      obtain ⟨_, ⟨v, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup ⟨_, (he g v).symm⟩ (W.2.2 g z hz)⟩
  have hV : LinearMap.range e.toLinearMap = V.1 ⊓ W.1ᗮ := by
    rw [sup_inf_assoc_of_le _ hR, Submodule.inf_orthogonal_eq_bot, sup_bot_eq]
  exact ⟨V, le_sup_right, e.equivRange.toHomeomorph.trans (Homeomorph.setCongr
    (congrArg (fun S : Submodule ℝ U => (S : Set U)) hV)), he⟩

end Extension

/-- The rotation of the sphere `ℂ ∪ {∞}`. -/
def turnSphere (z : Circle) (v : OnePoint ℂ) : OnePoint ℂ :=
  (rotation z).toHomeomorph.onePointCongr v

theorem continuous_turnSphere {S : Type*} [TopologicalSpace S] {f : S → Circle}
    {v : S → OnePoint ℂ} (hf : Continuous f) (hv : Continuous v) :
    Continuous fun x => turnSphere (f x) (v x) := by
  have h : Continuous fun p : Circle × OnePoint ℂ => turnSphere p.1 p.2 := by
    refine Published3.continuous_onePointCongr_family
      (φ := fun z : Circle => (rotation z).toHomeomorph)
      (show Continuous fun p : Circle × ℂ => (p.1 : ℂ) * p.2 by fun_prop)
      (show Continuous fun p : Circle × ℂ => (rotation p.1).symm p.2 from ?_)
    simp_rw [rotation_symm]
    exact show Continuous fun p : Circle × ℂ => ((p.1⁻¹ : Circle) : ℂ) * p.2 by fun_prop
  exact (h.comp (hf.prodMk hv) :)

theorem turnSphere_one (v : OnePoint ℂ) : turnSphere 1 v = v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (one_mul v)

theorem turnSphere_mul (z w : Circle) (v : OnePoint ℂ) :
    turnSphere (z * w) v = turnSphere z (turnSphere w v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (mul_assoc (z : ℂ) w v)

section Levels

variable {𝒰 : GUniverse Circle U} {s : ℕ+} (Y : OrthogonalGSpectrum.{0} (rootsOfUnity s))
  {W : 𝒰.indexingSet} (E : PlaneExtension s W)

/-- The underlying orthogonal spectrum of `Y` with the trivial action of the circle. -/
def untwisted : OrthogonalGSpectrum.{0} Circle where
  obj := { V := Y.obj.V, ρ := 1 }
  property _ := continuous_snd

/-- The action of the circle on the level of `W` through the action on `W`. -/
def turnLevel (W : 𝒰.indexingSet) (z : Circle) (y : Y.obj.V.X (nn W)) : Y.obj.V.X (nn W) :=
  Y.obj.V.act (nn W) (rho W z) y

theorem continuous_turnLevel {S : Type*} [TopologicalSpace S] {f : S → Circle}
    {y : S → Y.obj.V.X (nn W)} (hf : Continuous f) (hy : Continuous y) :
    Continuous fun x => turnLevel Y W (f x) (y x) :=
  (Y.obj.V.continuous_act _).comp (((continuous_rho W).comp hf).prodMk hy)

theorem turnLevel_mul (z w : Circle) (y : Y.obj.V.X (nn W)) :
    turnLevel Y W (z * w) y = turnLevel Y W z (turnLevel Y W w y) := by
  rw [turnLevel, map_mul, Y.obj.V.act_mul]; rfl

theorem turnLevel_one (y : Y.obj.V.X (nn W)) : turnLevel Y W 1 y = y := by
  rw [turnLevel, map_one, Y.obj.V.act_one]

theorem turnLevel_base (z : Circle) : turnLevel Y W z (Y.obj.V.base _) = Y.obj.V.base _ :=
  Y.obj.V.act_base _ _

theorem turnLevel_smul (z : Circle) (h : rootsOfUnity s) (y : Y.obj.V.X (nn W)) :
    turnLevel Y W z (h • y) = h • turnLevel Y W z y :=
  ((Y.obj.ρ h).f_act _ _ y).symm

/-- The structure map from the level of `W` to the level of `V`, on the sphere of the plane. -/
def planeMap : C(Y.obj.V.X (nn W) × OnePoint ℂ, Y.obj.V.X (nn E.V)) :=
  (sm (untwisted Y) W E.V E.le).comp ⟨fun p => (p.1, E.coord.onePointCongr p.2),
    continuous_fst.prodMk (E.coord.onePointCongr.continuous.comp continuous_snd)⟩

theorem planeMap_turn (z : Circle) (y : Y.obj.V.X (nn W)) (v : OnePoint ℂ) :
    planeMap Y E (turnLevel Y W z y, turnSphere (z ^ (s : ℕ)) v) =
      turnLevel Y E.V z (planeMap Y E (y, v)) := by
  induction v using OnePoint.rec with
  | infty =>
    have h := ((underlyingPrespectrum 𝒰).functor.obj (untwisted Y)).structureMap_infty W E.V E.le
    exact (h _).trans ((congrArg (turnLevel Y E.V z) (h y)).trans (turnLevel_base Y z)).symm
  | coe v => exact sm_act (untwisted Y) W E.V E.le z y _ _ (E.act_coord z v).symm

theorem planeMap_infty (y : Y.obj.V.X (nn W)) : planeMap Y E (y, .infty) = Y.obj.V.base _ :=
  ((underlyingPrespectrum 𝒰).functor.obj (untwisted Y)).structureMap_infty W E.V E.le y

theorem planeMap_base (v : OnePoint ℂ) : planeMap Y E (Y.obj.V.base _, v) = Y.obj.V.base _ :=
  ((underlyingPrespectrum 𝒰).functor.obj (untwisted Y)).structureMap_base W E.V E.le _

theorem planeMap_smul (h : rootsOfUnity s) (y : Y.obj.V.X (nn W)) (v : OnePoint ℂ) :
    planeMap Y E (h • y, v) = h • planeMap Y E (y, v) :=
  (congrArg (Y.obj.V.act _ _) ((Y.obj.ρ h).f_σ _ _ _ _ y _).symm).trans
    ((Y.obj.ρ h).f_act _ _ _).symm

end Levels

end ComplementaryLemmas.TransferMaps
