/-
A torus level of a smooth function as the plane modulo the lattice of integer points.
-/
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# A torus level as a quotient of the plane

A regular level of genus one in a compact oriented three-manifold is the image of a smooth map of
the plane that has the integer lattice as periods, has smooth local left inverses and is a
quotient map onto the level.  An automorphism of the lattice carries such a map to another one.

* `WaldhausenSphere.PlaneCover h`: such a map for the zero set of `h`.
* `WaldhausenSphere.nonempty_planeCover`: it exists in genus one.
* `WaldhausenSphere.PlaneCover.reparametrise`: the action of the automorphisms of the lattice.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- The point of the plane with the given integer coordinates. -/
def latticePoint (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

/-- The linear map of the plane extending a homomorphism of the lattice. -/
def latticeExtend (L : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (latticePoint (L (1, 0))) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (latticePoint (L (0, 1)))

/-- The extension of an endomorphism of the lattice is linear in the two coordinates. -/
theorem latticeExtend_apply (L : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) (p : ℝ × ℝ) :
    latticeExtend L p = p.1 • latticePoint (L (1, 0)) + p.2 • latticePoint (L (0, 1)) :=
  rfl

/-- The extension agrees with the homomorphism on the lattice. -/
theorem latticeExtend_latticePoint (L : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) (a : ℤ × ℤ) :
    latticeExtend L (latticePoint a) = latticePoint (L a) := by
  have h : L a = a.1 • L (1, 0) + a.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [latticeExtend_apply, h]
  ext <;> simp [latticePoint]

/-- The extension respects composition. -/
theorem latticeExtend_comp_apply (L M : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) (p : ℝ × ℝ) :
    latticeExtend L (latticeExtend M p) = latticeExtend (L.comp M) p := by
  rw [latticeExtend_apply M, map_add, map_smul, map_smul, latticeExtend_latticePoint,
    latticeExtend_latticePoint, latticeExtend_apply (L.comp M)]
  rfl

/-- The extension of the identity is the identity. -/
theorem latticeExtend_id_apply (p : ℝ × ℝ) : latticeExtend LinearMap.id p = p := by
  rw [latticeExtend_apply]
  ext <;> simp [latticePoint]

/-- The automorphism of the plane extending an automorphism of the lattice. -/
def latticeEquiv (L : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse (latticeExtend L.toLinearMap)
    (latticeExtend L.symm.toLinearMap)
    (fun p => by
      rw [latticeExtend_comp_apply, show L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id from
        LinearMap.ext L.symm_apply_apply, latticeExtend_id_apply])
    (fun p => by
      rw [latticeExtend_comp_apply, show L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id from
        LinearMap.ext L.apply_symm_apply, latticeExtend_id_apply])

/-- The extension of an automorphism of the lattice agrees with it on lattice points. -/
theorem latticeEquiv_latticePoint (L : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) (a : ℤ × ℤ) :
    latticeEquiv L (latticePoint a) = latticePoint (L a) :=
  latticeExtend_latticePoint _ a

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- A smooth map of the plane onto the zero set of `h`, with the integer lattice as periods,
smooth local left inverses and the quotient topology. -/
structure PlaneCover (h : N → ℝ) where
  /-- The map. -/
  toFun : ℝ × ℝ → N
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ toFun
  map_eq_zero : ∀ p, h (toFun p) = 0
  apply_eq_iff : ∀ p q, toFun p = toFun q ↔ ∃ a : ℤ × ℤ, q = p + latticePoint a
  exists_leftInverse : ∀ p, ∃ P : N → ℝ × ℝ,
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ P (toFun p) ∧ ∀ᶠ v in 𝓝 p, P (toFun v) = v
  isOpenQuotientMap : IsOpenQuotientMap
    (fun p => ⟨toFun p, map_eq_zero p⟩ : ℝ × ℝ → {x // h x = 0})
  isCoveringMap : IsCoveringMap
    (fun p => ⟨toFun p, map_eq_zero p⟩ : ℝ × ℝ → {x // h x = 0})

namespace PlaneCover

/-- A plane cover is continuous. -/
theorem continuous (f : PlaneCover h) : Continuous f.toFun := f.contMDiff.continuous

/-- Adding a lattice point does not change the image. -/
theorem apply_add (f : PlaneCover h) (p : ℝ × ℝ) (a : ℤ × ℤ) :
    f.toFun (p + latticePoint a) = f.toFun p :=
  ((f.apply_eq_iff _ _).2 ⟨a, rfl⟩).symm

/-- Every point of the zero set is an image. -/
theorem exists_apply_eq (f : PlaneCover h) {x : N} (hx : h x = 0) : ∃ p, f.toFun p = x :=
  let ⟨p, hp⟩ := f.isOpenQuotientMap.surjective ⟨x, hx⟩
  ⟨p, congrArg Subtype.val hp⟩

/-- The map composed with an automorphism of the lattice. -/
def reparametrise (f : PlaneCover h) (L : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) : PlaneCover h where
  toFun p := f.toFun (latticeEquiv L p)
  contMDiff := f.contMDiff.comp (latticeEquiv L).contDiff.contMDiff
  map_eq_zero _ := f.map_eq_zero _
  apply_eq_iff p q := by
    rw [f.apply_eq_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨L.symm a, (latticeEquiv L).injective ?_⟩
      rw [map_add, latticeEquiv_latticePoint, L.apply_symm_apply, ha]
    · rintro ⟨a, rfl⟩
      exact ⟨L a, by rw [map_add, latticeEquiv_latticePoint]⟩
  exists_leftInverse p := by
    obtain ⟨P, hP, hPe⟩ := f.exists_leftInverse (latticeEquiv L p)
    refine ⟨fun x => (latticeEquiv L).symm (P x),
      (latticeEquiv L).symm.contDiff.contMDiff.contMDiffAt.comp _ hP, ?_⟩
    filter_upwards [(latticeEquiv L).continuous.continuousAt.preimage_mem_nhds hPe] with v hv
    rw [show P (f.toFun (latticeEquiv L v)) = latticeEquiv L v from hv,
      ContinuousLinearEquiv.symm_apply_apply]
  isOpenQuotientMap :=
    f.isOpenQuotientMap.comp (latticeEquiv L).toHomeomorph.isOpenQuotientMap
  isCoveringMap := f.isCoveringMap.comp_homeomorph (latticeEquiv L).toHomeomorph

end PlaneCover

/-- The standard linear identification of the plane with the Euclidean plane. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm

/-- The first coordinate of a pair as a vector. -/
theorem planeEquiv_zero (p : ℝ × ℝ) : planeEquiv p 0 = p.1 := rfl

/-- The second coordinate of a pair as a vector. -/
theorem planeEquiv_one (p : ℝ × ℝ) : planeEquiv p 1 = p.2 := rfl

/-- A space of type `(1, 0, 0)` is homeomorphic to the torus. -/
theorem nonempty_torus_homeomorph {S : Type*} [TopologicalSpace S]
    (hS : Surface.IsOfType S 1 0 0) : Nonempty (Circle × Circle ≃ₜ S) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  refine ⟨Surface.torusHomeomorphStandard.trans (Homeomorph.trans ?_ e.symm)⟩
  exact (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp))

/-- A regular zero set of genus one in a compact oriented three-manifold has a plane cover. -/
theorem nonempty_planeCover [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (o : Canon.ManifoldOrientation (𝓡 3) N) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hr : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hg : HasGenus h 1) :
    Nonempty (PlaneCover h) := by
  obtain ⟨m⟩ := Canon.Chartwise.nonempty_levelModel o hs hr
  obtain ⟨e⟩ := nonempty_torus_homeomorph hg
  obtain ⟨Φ, -⟩ := Canon.exists_diffeomorph_areIsotopic
    (Canon.circleProdHomeomorph.trans ((e : Circle × Circle ≃ₜ {x | h x = 0}).trans
      m.zeroHomeomorph.symm))
  set F : ℝ × ℝ → N := fun p => m.collar (Φ (Canon.FlatTorus.quot (planeEquiv p)), 0)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F :=
    m.isLocalDiffeomorph.contMDiff.comp ((Φ.contMDiff.comp
      (Canon.FlatTorus.contMDiff_quot.comp planeEquiv.contDiff.contMDiff)).prodMk contMDiff_const)
  have h0 : ∀ p, h (F p) = 0 := fun p => (m.zero_iff _ _).2 rfl
  refine ⟨⟨F, hF, h0, fun p q => ?_, fun p => ?_, ?_, ?_⟩⟩
  · constructor
    · intro hpq
      have h1 := Φ.injective (congrArg Prod.fst (m.injective hpq))
      obtain ⟨i, hi⟩ := Canon.FlatTorus.quot_eq_iff.1 h1.symm 0
      obtain ⟨j, hj⟩ := Canon.FlatTorus.quot_eq_iff.1 h1.symm 1
      exact ⟨(i, j), Prod.ext hi hj⟩
    · rintro ⟨a, rfl⟩
      refine congrArg (fun y => m.collar (Φ y, 0)) (Canon.FlatTorus.quot_eq_iff.2 fun k => ?_)
      match k with
      | 0 => exact ⟨-a.1, by simp [planeEquiv_zero, latticePoint]⟩
      | 1 => exact ⟨-a.2, by simp [planeEquiv_one, latticePoint]⟩
  · obtain ⟨G, hG, hGe⟩ := m.isLocalDiffeomorph (Φ (Canon.FlatTorus.quot (planeEquiv p)), (0 : ℝ))
    have hbox : planeEquiv p ∈ Canon.FlatTorus.box (planeEquiv p) := fun i => by simp
    have htarget : F p ∈ G.target := by
      rw [show F p = G _ from hGe hG]
      exact G.map_source hG
    have hfst : (G.symm (F p)).1 = Φ (Canon.FlatTorus.quot (planeEquiv p)) := by
      rw [show F p = G _ from hGe hG, show G.symm (G _) = _ from G.left_inv hG]
    set c := Canon.FlatTorus.chart (planeEquiv p)
    have hcs : Canon.FlatTorus.quot (planeEquiv p) ∈ c.source := by
      rw [Canon.FlatTorus.chart_source]
      exact mem_image_of_mem _ hbox
    refine ⟨fun x => planeEquiv.symm (c (Φ.symm (G.symm x).1)), ?_, ?_⟩
    · have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c (Φ.symm (G.symm (F p)).1) := by
        rw [hfst, Diffeomorph.symm_apply_apply]
        exact contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨_, rfl⟩) hcs
      have hinv : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun x => Φ.symm (G.symm x).1) (F p) :=
        Φ.symm.contMDiff.contMDiffAt.comp (F p) (contMDiffAt_fst.comp (F p)
          (G.contMDiffOn_invFun.contMDiffAt (G.open_target.mem_nhds htarget)))
      exact planeEquiv.symm.contDiff.contMDiff.contMDiffAt.comp (F p) (hc.comp (F p) hinv)
    · have hcont : Continuous fun v : ℝ × ℝ =>
          (Φ (Canon.FlatTorus.quot (planeEquiv v)), (0 : ℝ)) :=
        (Φ.continuous.comp (Canon.FlatTorus.isOpenQuotientMap_quot.continuous.comp
          planeEquiv.continuous)).prodMk continuous_const
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hG),
        planeEquiv.continuous.continuousAt.preimage_mem_nhds
          ((Canon.FlatTorus.isOpen_box _).mem_nhds hbox)] with v hv hvb
      rw [show F v = G _ from hGe hv, show G.symm (G _) = _ from G.left_inv hv,
        Diffeomorph.symm_apply_apply, Canon.FlatTorus.chart_quot hvb,
        ContinuousLinearEquiv.symm_apply_apply]
  · exact m.zeroHomeomorph.isOpenQuotientMap.comp (Φ.toHomeomorph.isOpenQuotientMap.comp
      (Canon.FlatTorus.isOpenQuotientMap_quot.comp planeEquiv.toHomeomorph.isOpenQuotientMap))
  · exact (Canon.FiniteGauge.TorusCover.isQuotientCoveringMap_proj.isCoveringMap.comp_homeomorph
      (planeEquiv.toHomeomorph.trans (PiLp.homeomorph 2 fun _ : Fin 2 => ℝ))).homeomorph_comp
      (Φ.toHomeomorph.trans m.zeroHomeomorph)

end WaldhausenSphere
