/-
A level of a collar and the closed band have one fundamental group, also pulled back.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CollarLevels
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Levels and bands pulled back

A level of the collar of a surface is a deformation retract of a band of levels around it.  Pulled
back along a map homotopic to the identity that has a section, an injective path connected set
keeps its group, so the pulled back level carries the group of the pulled back band.

## Main results

* `CyclicSurgery.bijective_map_level`: a level in a band.
* `CyclicSurgery.bijective_map_restrictPreimage`: pulling back.
* `CyclicSurgery.bijective_map_preimage_level`: the pulled back level in the pulled back band.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

variable {M : Type*} [TopologicalSpace M] (C : Canon.TwoSidedCut M)

/-- The level of height `c` of a band and the band, with the projection along the collar. -/
def levelHomotopyEquiv {T : Set ℝ} (hT : Convex ℝ T) {c : ℝ} (hc : c ∈ T) :
    ContinuousMap.HomotopyEquiv (collarBand C {c}) (collarBand C T) :=
  let coord : C(collarBand C T, C.surface × ℝ) :=
    ⟨fun y => C.coord ⟨y, image_subset_range _ _ y.2⟩,
      C.continuous_coord.comp (continuous_subtype_val.subtype_mk _)⟩
  have hcoord : ∀ y : collarBand C T, C.collar (coord y) = (y : M) := fun y => C.collar_coord _
  have hmem : ∀ y : collarBand C T, (coord y).2 ∈ T := fun y => by
    have h := y.2
    rw [← hcoord y] at h
    exact (collar_mem_collarBand C).1 h
  let up : C(collarBand C {c}, collarBand C T) :=
    ⟨inclusion (collarBand_mono C (singleton_subset_iff.2 hc)), continuous_inclusion _⟩
  let down : C(collarBand C T, collarBand C {c}) :=
    ⟨fun y => ⟨C.collar ((coord y).1, c), (collar_mem_collarBand C).2 rfl⟩,
      (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  { toFun := up
    invFun := down
    left_inv := by
      have e : down.comp up = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (by
        obtain ⟨⟨s, t⟩, ⟨-, rfl⟩, hy⟩ := y.2
        have e : coord (up y) = (s, t) :=
          C.isOpenEmbedding.injective ((hcoord (up y)).trans hy.symm)
        show C.collar ((coord (up y)).1, t) = y
        rw [e, hy])
      rw [e]
    right_inv := ⟨{
      toFun := fun q => ⟨C.collar ((coord q.2).1, (1 - (q.1 : ℝ)) * c + q.1 * (coord q.2).2),
        (collar_mem_collarBand C).2
          (hT hc (hmem q.2) (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring))⟩
      continuous_toFun := (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp [up, down])
      map_one_left := fun y => Subtype.ext (by simp [hcoord]) }⟩ }

/-- A level has the group of a band around it. -/
theorem bijective_map_level {T : Set ℝ} (hT : Convex ℝ T) {c : ℝ} (hc : c ∈ T)
    (x : collarBand C {c}) :
    Bijective (FundamentalGroup.map
      (⟨inclusion (collarBand_mono C (singleton_subset_iff.2 hc)), continuous_inclusion _⟩ :
        C(collarBand C {c}, collarBand C T)) x) :=
  FundamentalGroup.map_bijective_of_homotopyEquiv (levelHomotopyEquiv C hT hc) x

/-- **Pulling back.** Along a map homotopic to the identity that has a section, a set whose path
connected preimage is injective has the group of that preimage. -/
theorem bijective_map_restrictPreimage {R e : C(M, M)} (hR : R.Homotopic (ContinuousMap.id M))
    (he : ∀ y, R (e y) = y) {A : Set M} (hpc : IsPathConnected (R ⁻¹' A))
    (hA : Manifold3.IsPi1Injective (R ⁻¹' A)) (x : R ⁻¹' A) :
    Bijective (FundamentalGroup.map (R.restrictPreimage A) x) := by
  let G := R.restrictPreimage A
  let s : C(A, R ⁻¹' A) :=
    ⟨fun y => ⟨e y, show R (e y) ∈ A by rw [he]; exact y.2⟩, by fun_prop⟩
  have hGs : G.comp s = ContinuousMap.id A :=
    ContinuousMap.ext fun y => Subtype.ext (he y)
  refine ⟨Canon.fundamentalGroup_map_injective_of_comp
    (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))) ?_, fun q => ?_⟩
  · refine Canon.fundamentalGroup_map_injective_of_homotopic ?_ (hA x)
    have h := hR.symm.comp (ContinuousMap.Homotopic.refl
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R ⁻¹' A, M)))
    rw [ContinuousMap.id_comp] at h
    exact h
  have := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨p⟩ := PathConnectedSpace.joined (s (G x)) x
  let P := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map G.continuous)
  obtain ⟨γ, hγ⟩ := FundamentalGroup.map_surjective_of_comp_eq_id G s hGs (G x) (P.symm q)
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath p γ, ?_⟩
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hγ]
  exact P.apply_symm_apply q

/-- **The pulled back level.** Where the preimages of a level and of the band are path connected
and injective, the one has the group of the other. -/
theorem bijective_map_preimage_level {R e : C(M, M)} (hR : R.Homotopic (ContinuousMap.id M))
    (he : ∀ y, R (e y) = y) (hS : Manifold3.IsPi1Injective C.surface)
    (hpre : ∀ A : Set M, Manifold3.IsPi1Injective A → Manifold3.IsPi1Injective (R ⁻¹' A))
    {T : Set ℝ} (hT : Convex ℝ T) {c : ℝ} (hc : c ∈ T)
    (hpc : IsPathConnected (R ⁻¹' collarBand C {c})) (hpT : IsPathConnected (R ⁻¹' collarBand C T))
    {F P : Set M} (hF : F = R ⁻¹' collarBand C {c}) (hP : P = R ⁻¹' collarBand C T) (h : F ⊆ P)
    (x : F) :
    Bijective (FundamentalGroup.map (⟨inclusion h, continuous_inclusion h⟩ : C(F, P)) x) := by
  subst hF hP
  have hline := isPi1Injective_collarBand C hS c
  have hband : Manifold3.IsPi1Injective (collarBand C T) := by
    intro y
    let E := levelHomotopyEquiv C hT hc
    let v : C(collarBand C T, M) := ⟨Subtype.val, continuous_subtype_val⟩
    refine Canon.fundamentalGroup_map_injective_of_homotopic
      (f := v.comp (E.toFun.comp E.invFun)) ?_ fun a b hab => ?_
    · have := (ContinuousMap.Homotopic.refl v).comp E.right_inv
      rwa [ContinuousMap.comp_id] at this
    · refine (FundamentalGroup.map_bijective_of_homotopyEquiv E.symm y).1 (hline _ ?_)
      exact (FundamentalGroup.map_comp_apply (v.comp E.toFun) E.invFun y a).symm.trans
        (hab.trans (FundamentalGroup.map_comp_apply (v.comp E.toFun) E.invFun y b))
  let i : C(R ⁻¹' collarBand C {c}, R ⁻¹' collarBand C T) := ⟨inclusion h, continuous_inclusion h⟩
  let k : C(collarBand C {c}, collarBand C T) :=
    ⟨inclusion (collarBand_mono C (singleton_subset_iff.2 hc)), continuous_inclusion _⟩
  have hcomp : ⇑(FundamentalGroup.map (R.restrictPreimage _) (i x)) ∘
      ⇑(FundamentalGroup.map i x) =
        ⇑(FundamentalGroup.map k _) ∘ ⇑(FundamentalGroup.map (R.restrictPreimage _) x) :=
    funext fun γ => (FundamentalGroup.map_comp_apply (R.restrictPreimage _) i x γ).symm.trans
      (FundamentalGroup.map_comp_apply k (R.restrictPreimage _) x γ)
  refine (Bijective.of_comp_iff' (bijective_map_restrictPreimage hR he hpT (hpre _ hband) (i x))
    _).1 ?_
  rw [hcomp]
  exact (bijective_map_level C hT hc _).comp
    (bijective_map_restrictPreimage hR he hpc (hpre _ hline) x)

end CyclicSurgery

end
