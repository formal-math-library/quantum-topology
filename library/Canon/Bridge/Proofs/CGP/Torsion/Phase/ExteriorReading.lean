/-
Fields of the exterior of a tube read in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Frame
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Gluing
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.LinkFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer

/-!
# Fields of the exterior read in space

A reading of a tube in space turns vector fields on the exterior of the tube in the sphere into
fields of vectors on a region of space, and homotopies of fields into families.  Where the field
is carried by the surgery map they agree with the fields read through the gluing.

## Main definitions

* `Knot.Tube.SpaceReading.spaceMap`, `Knot.Tube.SpaceReading.spaceExterior`,
  `Knot.Tube.SpaceReading.read`

## Main results

* `Knot.Tube.SpaceReading.exists_readFamily`: homotopies of fields read in space.
* `Knot.Tube.SpaceReading.read_eq_pullVector`: fields carried by the surgery map.
* `Knot.Tube.SpaceReading.connectedComponentIn_exterior`: the exterior is connected.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon

namespace Knot.Tube.SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading)

/-- The map of space into the sphere of the reading. -/
def spaceMap (y : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  S.toDiffeo.symm (Canon.toSphereThree y)

/-- The exterior of the tube read in space. -/
def spaceExterior : Set (EuclideanSpace ℝ (Fin 3)) := S.spaceMap ⁻¹' T.exterior

/-- A field of the sphere read in space. -/
def read (Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  pullVector S.spaceMap Y

theorem isLocalDiffeomorphAt_spaceMap (y : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ S.spaceMap y :=
  (Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).comp
    (hg := S.toDiffeo.symm.isLocalDiffeomorph _)

theorem continuous_spaceMap : Continuous S.spaceMap :=
  continuous_iff_continuousAt.2 fun y =>
    (S.isLocalDiffeomorphAt_spaceMap y).contMDiffAt.continuousAt

theorem spaceMap_ne_pole (y : EuclideanSpace ℝ (Fin 3)) :
    S.spaceMap y ≠ S.toDiffeo.symm spherePole := fun h => by
  have h' := S.toDiffeo.symm.injective h
  rw [Knot.toSphereThree_eq_stereoInv] at h'
  exact stereoInv_ne_spherePole y h'

/-- The point at infinity of the reading lies in the exterior. -/
theorem pole_mem_exterior : S.toDiffeo.symm spherePole ∈ T.exterior := by
  intro h
  obtain ⟨i, ⟨t, z⟩, ⟨-, hz⟩, e⟩ := mem_iUnion.1 h
  rw [mem_ball_zero_iff] at hz
  have hs : ∃ w : ℂ, compressDisc w = z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, compressDisc_zero⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      (show ContinuousOn compressRadius (Icc (0 : ℝ) (1 / 8)) by
        unfold compressRadius
        exact (continuous_const.mul continuous_id).continuousOn.div
          (Continuous.continuousOn (by fun_prop)) fun r _ =>
          (Real.sqrt_pos.2 (by positivity)).ne')
      (show ‖z‖ ∈ Icc (compressRadius 0) (compressRadius (1 / 8)) by
        rw [compressRadius_eighth, show compressRadius 0 = 0 by simp [compressRadius]]
        exact ⟨hn.le, hz.le⟩)
    refine ⟨(r : ℂ) * (z / (‖z‖ : ℂ)), ?_⟩
    rw [compressDisc_mul (by rw [norm_div, Complex.norm_real, norm_norm, div_self hn.ne']) hr0,
      hr]
    field_simp [Complex.ofReal_ne_zero.2 hn.ne']
  obtain ⟨w, rfl⟩ := hs
  have h1 := S.stereoInv_tube i ((2 * π)⁻¹ * t) w
  rw [mul_inv_cancel_left₀ (by positivity), e, Diffeomorph.apply_symm_apply] at h1
  exact stereoInv_ne_spherePole _ h1

omit S in
/-- The exterior of a tube of a link of the sphere is connected. -/
theorem connectedComponentIn_exterior {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ T.exterior) : connectedComponentIn T.exterior x = T.exterior := by
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have : PathConnectedSpace ↥L.complement := by
    have h := T.isPathConnected_complementOf Finset.univ
    rw [L.complementOf_univ] at h
    exact isPathConnected_iff_pathConnectedSpace.1 h
  have : PathConnectedSpace ↥T.exterior := Function.Surjective.pathConnectedSpace
    (fun y => ⟨T.exteriorInclusion y, T.exteriorRetraction_exteriorInclusion y⟩)
    T.exteriorRetraction.continuous
  exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hx

/-- Continuous fields of the exterior are read continuously. -/
theorem continuousOn_read {Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hY : ContinuousOn (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) _)) T.exterior) :
    ContinuousOn (S.read Y) S.spaceExterior :=
  continuousOn_iff_continuous_domRestrict.2 <| continuous_iff_continuousAt.2 fun _ =>
    continuousAt_inverse_differential (f := S.spaceMap)
      (y := fun z : S.spaceExterior => (z : EuclideanSpace ℝ (Fin 3)))
      (W := fun y : S.spaceExterior => (⟨S.spaceMap y, Y (S.spaceMap y)⟩ : TangentBundle (𝓡 3) _))
      continuous_subtype_val.continuousAt
      (hY.comp_continuous (S.continuous_spaceMap.comp continuous_subtype_val)
        fun y => y.2).continuousAt
      (fun _ => rfl) (S.isLocalDiffeomorphAt_spaceMap _)

theorem differential_read
    (Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x)
    (y : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) (𝓡 3) S.spaceMap y (S.read Y y) =
      (Y (S.spaceMap y) : EuclideanSpace ℝ (Fin 3)) :=
  differential_pullVector (S.isLocalDiffeomorphAt_spaceMap y)

theorem read_ne_zero {Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {y : EuclideanSpace ℝ (Fin 3)} (hY : Y (S.spaceMap y) ≠ 0) : S.read Y y ≠ 0 := fun h => by
  have h' := S.differential_read Y y
  rw [h, map_zero] at h'
  exact hY h'.symm

theorem read_neg (Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x)
    (y : EuclideanSpace ℝ (Fin 3)) : S.read (fun x => -Y x) y = -S.read Y y :=
  map_neg (differential (𝓡 3) (𝓡 3) S.spaceMap y).inverse (Y (S.spaceMap y))

theorem read_congr {Y Y' : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {y : EuclideanSpace ℝ (Fin 3)} (h : Y (S.spaceMap y) = Y' (S.spaceMap y)) :
    S.read Y y = S.read Y' y :=
  congrArg (differential (𝓡 3) (𝓡 3) S.spaceMap y).inverse h

/-- A homotopy of fields off the point at infinity, read in space. -/
theorem exists_readFamily {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {F : ℝ → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hF : ContinuousOn (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) _)) (Icc 0 1 ×ˢ A))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F t x ≠ 0) {R : Set (EuclideanSpace ℝ (Fin 3))}
    (hR : ∀ y ∈ R, S.spaceMap y ∈ A) :
    ∃ G : C(↥R × ℝ, EuclideanSpace ℝ (Fin 3)), (∀ p, G p ≠ 0) ∧
      ∀ (y : R), ∀ t ∈ Icc (0 : ℝ) 1, G (y, t) = S.read (F t) y := by
  let c : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  refine ⟨⟨fun p => S.read (F (c p.2)) p.1, continuous_iff_continuousAt.2 fun p =>
    continuousAt_inverse_differential (f := S.spaceMap)
      (y := fun p : ↥R × ℝ => (p.1 : EuclideanSpace ℝ (Fin 3)))
      (W := fun p : ↥R × ℝ =>
        (⟨S.spaceMap p.1, F (c p.2) (S.spaceMap p.1)⟩ : TangentBundle (𝓡 3) _))
      (continuous_subtype_val.comp continuous_fst).continuousAt
      (hF.comp_continuous ((hcc.comp continuous_snd).prodMk
        (S.continuous_spaceMap.comp (continuous_subtype_val.comp continuous_fst)))
        fun p => ⟨hc _, hR _ p.1.2⟩).continuousAt
      (fun _ => rfl) (S.isLocalDiffeomorphAt_spaceMap _)⟩,
    fun p => S.read_ne_zero (hne _ (hc _) _ (hR _ p.1.2)), fun y t ht => ?_⟩
  show S.read (F (c t)) y = _
  simp [c, projIcc_of_mem _ ht]

/-- A field carried by the surgery map is read as the field. -/
theorem read_eq_pullVector {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {X : ∀ x : M, TangentSpace (𝓡 3) x} {y : EuclideanSpace ℝ (Fin 3)}
    (hφ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ (S.spaceMap y))
    (h : (X (φ (S.spaceMap y)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) φ (S.spaceMap y) (Y (S.spaceMap y))) :
    S.read Y y = pullVector ((φ ∘ S.toDiffeo.symm) ∘ Canon.toSphereThree) X y := by
  have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ S.spaceMap) y :=
    (S.isLocalDiffeomorphAt_spaceMap y).comp (hg := hφ)
  refine (pullVector_eq_of_differential (f := φ ∘ S.spaceMap) (s := X) hc ?_).symm
  have hd := differential_comp (I := 𝓡 3) (J := 𝓡 3) (K := 𝓡 3) (g := φ) (f := S.spaceMap)
    (x := y) (hφ.contMDiffAt.mdifferentiableAt (by simp))
    ((S.isLocalDiffeomorphAt_spaceMap y).contMDiffAt.mdifferentiableAt (by simp))
  rw [hd]
  show differential (𝓡 3) (𝓡 3) φ (S.spaceMap y)
    (differential (𝓡 3) (𝓡 3) S.spaceMap y (S.read Y y)) = _
  rw [S.differential_read]
  exact h.symm

end Knot.Tube.SpaceReading
