/-
The height function of a cylinder: smoothness, level sets, absence of critical points.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.Cylinder
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The height function of a cylinder

The cylinder `[0, 1] × M` over a closed oriented manifold `M` has the height function
`(t, x) ↦ t`.  It is smooth, it vanishes exactly on the incoming end, it takes the value `1`
exactly on the outgoing end, and it has no critical point.  Its level sets are the slices
`{t} × M`, whose connected components are the slices `{t} × K` over the components `K` of `M`.
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- The height function of the cylinder over `M`: the segment coordinate of a point of
`[0, 1] × M`. -/
def cylinderHeight (x : (cylinder M).carrier) : ℝ := ((cylinderDiffeomorph M x).1 : ℝ)

/-- The height function of a cylinder is smooth. -/
theorem contMDiff_cylinderHeight : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (cylinderHeight M) :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp (cylinderDiffeomorph M).contMDiff)

/-- The height function of a cylinder takes its values in `[0, 1]`. -/
theorem cylinderHeight_mem_Icc (x : (cylinder M).carrier) :
    cylinderHeight M x ∈ Icc (0 : ℝ) 1 :=
  (cylinderDiffeomorph M x).1.2

/-- The height of the point `(t, x)` of the cylinder. -/
theorem cylinderHeight_symm_apply (t : Icc (0 : ℝ) 1) (x : M.carrier) :
    cylinderHeight M ((cylinderDiffeomorph M).symm (t, x)) = t := by
  simp [cylinderHeight]

/-- The height of a point of the in-collar of the cylinder. -/
theorem cylinderHeight_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderHeight M ((cylinder M).inCollar p) = collarProfile (halfLineCoord p.1) :=
  cylinderInCollar_fst p

/-- The height of a point of the out-collar of the cylinder. -/
theorem cylinderHeight_outCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderHeight M ((cylinder M).outCollar p) = 1 - collarProfile (halfLineCoord p.1) :=
  cylinderOutCollar_fst p

/-- The height function of a cylinder vanishes exactly on the incoming end. -/
theorem cylinderHeight_preimage_zero :
    cylinderHeight M ⁻¹' {0} = (cylinder M).inCollar '' {p | p.1.1 0 = 0} := by
  ext x
  constructor
  · intro hx
    refine ⟨(halfLineMk 0, (cylinderDiffeomorph M x).2), by simp [halfLineMk], ?_⟩
    exact (cylinderDiffeomorph M).injective
      ((cylinderDiffeomorph_inCollar_zero _).trans (Prod.ext (Subtype.ext hx.symm) rfl))
  · rintro ⟨p, hp, rfl⟩
    have hp' : halfLineCoord p.1 = 0 := hp
    simp [cylinderHeight_inCollar, hp', collarProfile_zero]

/-- The height function of a cylinder takes the value `1` exactly on the outgoing end. -/
theorem cylinderHeight_preimage_one :
    cylinderHeight M ⁻¹' {1} = (cylinder M).outCollar '' {p | p.1.1 0 = 0} := by
  ext x
  constructor
  · intro hx
    refine ⟨(halfLineMk 0, (cylinderDiffeomorph M x).2), by simp [halfLineMk], ?_⟩
    exact (cylinderDiffeomorph M).injective
      ((cylinderDiffeomorph_outCollar_zero _).trans (Prod.ext (Subtype.ext hx.symm) rfl))
  · rintro ⟨p, hp, rfl⟩
    have hp' : halfLineCoord p.1 = 0 := hp
    simp [cylinderHeight_outCollar, hp', collarProfile_zero]

/-- The differential of the height function of a cylinder vanishes nowhere. -/
theorem mfderiv_cylinderHeight_ne_zero (x : (cylinder M).carrier) :
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (cylinderHeight M) x ≠ 0 := by
  intro h0
  set t : Icc (0 : ℝ) 1 := (cylinderDiffeomorph M x).1 with ht
  set γ : Icc (0 : ℝ) 1 → (cylinder M).carrier :=
    fun s => (cylinderDiffeomorph M).symm (s, (cylinderDiffeomorph M x).2) with hγ
  have hγt : γ t = x := by simp [hγ, ht]
  have hγd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ (m + 1)) γ t :=
    ((cylinderDiffeomorph M).symm.mdifferentiable (by simp)).mdifferentiableAt.comp t
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hcomp : cylinderHeight M ∘ γ = (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
    funext s
    simp [hγ, cylinderHeight]
  have hd : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (cylinderHeight M) (γ t) :=
    (contMDiff_cylinderHeight M).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp t hd hγd
  rw [hcomp, hγt, h0] at h1
  have h2 := mfderiv_subtypeVal_Icc_one t
  rw [h1] at h2
  exact zero_ne_one (α := ℝ) h2

/-- A point of the cylinder is a critical point of `g ∘ height` exactly when the derivative of
`g` vanishes at its height. -/
theorem isCriticalPoint_comp_cylinderHeight_iff {g : ℝ → ℝ} {g' : ℝ} (x : (cylinder M).carrier)
    (hg : HasDerivAt g g' (cylinderHeight M x)) :
    IsCriticalPoint (𝓡∂ (m + 1)) (g ∘ cylinderHeight M) x ↔ g' = 0 := by
  have hd : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (cylinderHeight M) x :=
    (contMDiff_cylinderHeight M).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (cylinderHeight M x) :=
    hg.differentiableAt.mdifferentiableAt
  have h1 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (g ∘ cylinderHeight M) x =
      g' • mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (cylinderHeight M) x := by
    rw [mfderiv_comp x hgd hd, mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    ext v
    exact mul_comm (G := ℝ) _ _
  constructor
  · rintro ⟨-, h0⟩
    rw [h1] at h0
    exact (smul_eq_zero.1 h0).resolve_right (mfderiv_cylinderHeight_ne_zero M x)
  · rintro rfl
    exact ⟨hgd.comp x hd, h1.trans (zero_smul _ _)⟩

/-- The height function of a cylinder has no critical point. -/
theorem not_isCriticalPoint_cylinderHeight (x : (cylinder M).carrier) :
    ¬ IsCriticalPoint (𝓡∂ (m + 1)) (cylinderHeight M) x :=
  fun h => mfderiv_cylinderHeight_ne_zero M x h.2

/-! ### Level sets and their connected components -/

/-- The connected component of a point in a slice `{t} × Y` of a product is the slice over the
connected component of its second coordinate. -/
theorem connectedComponentIn_singleton_prod_univ {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (t : X) (y : Y) :
    connectedComponentIn (({t} : Set X) ×ˢ (univ : Set Y)) (t, y) =
      {t} ×ˢ connectedComponent y := by
  apply Subset.antisymm
  · intro z hz
    refine ⟨(connectedComponentIn_subset _ _ hz).1, ?_⟩
    have hpre : IsPreconnected
        (Prod.snd '' connectedComponentIn (({t} : Set X) ×ˢ (univ : Set Y)) (t, y)) :=
      isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn
    exact hpre.subset_connectedComponent
      ⟨(t, y), mem_connectedComponentIn (by simp), rfl⟩ ⟨z, hz, rfl⟩
  · have hpre : IsPreconnected (({t} : Set X) ×ˢ connectedComponent y) :=
      isPreconnected_singleton.prod isPreconnected_connectedComponent
    exact hpre.subset_connectedComponentIn ⟨rfl, mem_connectedComponent⟩
      (prod_mono Subset.rfl (subset_univ _))

/-- The slice `{t} × K` of the cylinder at height `t` over the connected component `K`
of `M`. -/
def cylinderSlice (t : ℝ) (K : ConnectedComponents M.carrier) : Set (cylinder M).carrier :=
  {x | cylinderHeight M x = t ∧ ConnectedComponents.mk (cylinderDiffeomorph M x).2 = K}

/-- The part `[0, 1] × K` of the cylinder over the connected component `K` of `M`. -/
def cylinderTube (K : ConnectedComponents M.carrier) : Set (cylinder M).carrier :=
  {x | ConnectedComponents.mk (cylinderDiffeomorph M x).2 = K}

/-- The connected component of a point in its level set of the height function of a cylinder is
the slice at its height over the connected component of its second coordinate. -/
theorem connectedComponentIn_cylinderHeight_preimage (x : (cylinder M).carrier) :
    connectedComponentIn (cylinderHeight M ⁻¹' {cylinderHeight M x}) x =
      cylinderSlice M (cylinderHeight M x)
        (ConnectedComponents.mk (cylinderDiffeomorph M x).2) := by
  set e := (cylinderDiffeomorph M).toHomeomorph with he
  have hL : e '' (cylinderHeight M ⁻¹' {cylinderHeight M x}) =
      ({(cylinderDiffeomorph M x).1} : Set (Icc (0 : ℝ) 1)) ×ˢ (univ : Set M.carrier) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Subtype.ext hw, mem_univ _⟩
    · rintro ⟨hz, -⟩
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have : cylinderDiffeomorph M (e.symm z) = z := e.apply_symm_apply z
      simp only [mem_preimage, mem_singleton_iff, cylinderHeight, this]
      exact congrArg Subtype.val hz
  have h1 := e.image_connectedComponentIn (s := cylinderHeight M ⁻¹' {cylinderHeight M x})
    (x := x) rfl
  rw [hL] at h1
  have h2 : e x = ((cylinderDiffeomorph M x).1, (cylinderDiffeomorph M x).2) := rfl
  rw [h2, connectedComponentIn_singleton_prod_univ] at h1
  ext w
  have hw : w ∈ connectedComponentIn (cylinderHeight M ⁻¹' {cylinderHeight M x}) x ↔
      e w ∈ e '' connectedComponentIn (cylinderHeight M ⁻¹' {cylinderHeight M x}) x :=
    (e.injective.mem_set_image).symm
  rw [hw, h1]
  simp only [cylinderSlice, mem_prod, mem_singleton_iff, mem_ofPred_eq,
    ConnectedComponents.coe_eq_coe']
  exact and_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ Iff.rfl

/-- The connected component of a point of the cylinder is the part of the cylinder over the
connected component of its second coordinate. -/
theorem connectedComponent_eq_cylinderTube (x : (cylinder M).carrier) :
    connectedComponent x =
      cylinderTube M (ConnectedComponents.mk (cylinderDiffeomorph M x).2) := by
  set e := (cylinderDiffeomorph M).toHomeomorph with he
  have h1 := e.image_connectedComponentIn (s := univ) (x := x) (mem_univ _)
  have h2 : e x = ((cylinderDiffeomorph M x).1, (cylinderDiffeomorph M x).2) := rfl
  have : ConnectedSpace (Icc (0 : ℝ) 1) := inferInstanceAs (ConnectedSpace unitInterval)
  rw [image_univ, e.surjective.range_eq, connectedComponentIn_univ, connectedComponentIn_univ, h2,
    connectedComponent_prod,
    PreconnectedSpace.connectedComponent_eq_univ (cylinderDiffeomorph M x).1] at h1
  ext w
  have hw : w ∈ connectedComponent x ↔ e w ∈ e '' connectedComponent x :=
    (e.injective.mem_set_image).symm
  rw [hw, h1]
  simp only [cylinderTube, mem_prod, mem_univ, true_and, mem_ofPred_eq,
    ConnectedComponents.coe_eq_coe']
  exact Iff.rfl

/-- The point `(t, y)` of the cylinder lies in the slice at height `t` over the component
of `y`. -/
theorem symm_mem_cylinderSlice (t : Icc (0 : ℝ) 1) (y : M.carrier) :
    (cylinderDiffeomorph M).symm (t, y) ∈ cylinderSlice M t (ConnectedComponents.mk y) := by
  simp [cylinderSlice, cylinderHeight]

/-- The slice at height `0` over a component `K` of `M` is the part of the incoming end of the
cylinder over `K`. -/
theorem cylinderSlice_zero (K : ConnectedComponents M.carrier) :
    cylinderSlice M 0 K =
      (cylinder M).inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = K} := by
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    have hx' : x ∈ cylinderHeight M ⁻¹' {0} := hx
    rw [cylinderHeight_preimage_zero] at hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    exact ⟨z, ⟨hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
    have hz' : (cylinder M).inCollar z ∈ cylinderHeight M ⁻¹' {0} := by
      rw [cylinderHeight_preimage_zero]
      exact ⟨z, hz, rfl⟩
    exact ⟨hz', hK⟩

/-- The slice at height `1` over a component `K` of `M` is the part of the outgoing end of the
cylinder over `K`. -/
theorem cylinderSlice_one (K : ConnectedComponents M.carrier) :
    cylinderSlice M 1 K =
      (cylinder M).outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = K} := by
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    have hx' : x ∈ cylinderHeight M ⁻¹' {1} := hx
    rw [cylinderHeight_preimage_one] at hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    exact ⟨z, ⟨hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
    have hz' : (cylinder M).outCollar z ∈ cylinderHeight M ⁻¹' {1} := by
      rw [cylinderHeight_preimage_one]
      exact ⟨z, hz, rfl⟩
    exact ⟨hz', hK⟩

/-- Slices at one height over different components of `M` are different. -/
theorem cylinderSlice_injective {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (cylinderSlice M t) := by
  intro K K' h
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
  have hy := symm_mem_cylinderSlice M ⟨t, ht⟩ y
  rw [h] at hy
  simpa using hy.2

/-- The parts of the cylinder over different components of `M` are different. -/
theorem cylinderTube_injective : Function.Injective (cylinderTube M) := by
  intro K K' h
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
  have hy : (cylinderDiffeomorph M).symm (⟨0, by simp⟩, y) ∈
      cylinderTube M (ConnectedComponents.mk y) := by
    simp [cylinderTube]
  rw [h] at hy
  simpa [cylinderTube] using hy

/-- The slices at height `t` over the components of `M`, in any enumeration of the components,
are the connected components of the level set of the height function at `t`. -/
theorem range_cylinderSlice {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℕ}
    (o : Fin p ≃ ConnectedComponents M.carrier) :
    range (fun a => cylinderSlice M t (o a)) =
      {S | ∃ x, cylinderHeight M x = t ∧
        S = connectedComponentIn (cylinderHeight M ⁻¹' {t}) x} := by
  ext S
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (o a)
    have hx : cylinderHeight M ((cylinderDiffeomorph M).symm (⟨t, ht⟩, y)) = t :=
      cylinderHeight_symm_apply M ⟨t, ht⟩ y
    refine ⟨(cylinderDiffeomorph M).symm (⟨t, ht⟩, y), hx, ?_⟩
    have h := connectedComponentIn_cylinderHeight_preimage M
      ((cylinderDiffeomorph M).symm (⟨t, ht⟩, y))
    rw [hx] at h
    rw [h]
    simp [hy]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨o.symm (ConnectedComponents.mk (cylinderDiffeomorph M x).2), ?_⟩
    have h := connectedComponentIn_cylinderHeight_preimage M x
    rw [hx] at h
    rw [h]
    simp

/-- The union of the connected components of the cylinder that meet the slice at height `t`
over a component `K` of `M` is the part of the cylinder over `K`. -/
theorem biUnion_connectedComponentIn_cylinderSlice {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (K : ConnectedComponents M.carrier) :
    ⋃ x ∈ cylinderSlice M t K, connectedComponentIn univ x = cylinderTube M K := by
  ext w
  simp only [mem_iUnion, exists_prop, connectedComponentIn_univ]
  constructor
  · rintro ⟨x, hx, hw⟩
    rw [connectedComponent_eq_cylinderTube, hx.2] at hw
    exact hw
  · intro hw
    refine ⟨(cylinderDiffeomorph M).symm (⟨t, ht⟩, (cylinderDiffeomorph M w).2), ?_, ?_⟩
    · have h := symm_mem_cylinderSlice M ⟨t, ht⟩ (cylinderDiffeomorph M w).2
      rwa [show ConnectedComponents.mk (cylinderDiffeomorph M w).2 = K from hw] at h
    · rw [connectedComponent_eq_cylinderTube]
      simp [cylinderTube]

end BordismB
