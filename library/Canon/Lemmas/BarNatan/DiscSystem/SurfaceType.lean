/-
The components of a cobordism in the cylinder have a genus.
-/
import Canon.Lemmas.BarNatan.DiscSystem.Extended
import Canon.Lemmas.BarNatan.Underlying.Genus
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold3.FlatOrientable
import Canon.Lemmas.Manifold3.SeifertIsotopy.FaceDisc.Annulus
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.TopManifold.SubmanifoldPathConnected

/-!
# The genus of a component of a cobordism

The components of a locally flat cobordism in the cylinder are compact orientable surfaces, so each
of them has a genus, which its Euler characteristic and the number of its boundary circles
determine.

## Main results

* `BarNatan.DiscSystem.exists_genus`
-/

open Set Metric Topology TopManifold FurtherNotions AlgebraicTopology
open scoped Manifold

noncomputable section

namespace BarNatan.DiscSystem

open CylinderCobordism (solidCylinder)
open DiskCob3 (openCylinder IsCobordism)
open Underlying (border)

/-- The boundary of the closed cylinder. -/
theorem mem_boundary_iff {p : Cylinder} : p ∈ boundary 3 Cylinder ↔ incl p ∉ openCylinder := by
  have h1 : ‖(p.1 : ℂ)‖ < 1 ↔ ‖(p.1 : ℂ)‖ ≠ 1 :=
    (mem_closedBall_zero_iff.1 p.1.2).lt_iff_ne
  rw [boundary_closedBall_prod_unitInterval, incl, DiskCob3.mem_openCylinder, h1,
    unitInterval.coe_pos, unitInterval.pos_iff_ne_zero, unitInterval.coe_lt_one,
    unitInterval.lt_one_iff_ne_one]
  simp only [mem_ofPred_eq]
  tauto

/-- A compact connected orientable surface has a genus. -/
theorem exists_genus_of_isOrientableManifold {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (h : Port.IsOrientableManifold 2 X) :
    ∃ g : ℕ, eulerCharacteristic X =
      2 - 2 * g - Nat.card (ConnectedComponents (Port.manifoldBoundary 2 X)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨g, b, hT, -⟩ := h.exists_isSurfaceOfType x
  obtain ⟨σ⟩ := hT.boundaryComponents
  rw [Nat.card_congr σ, Nat.card_fin]
  rcases b.eq_zero_or_pos with rfl | hb
  · have hint : Port.manifoldInterior 2 X = univ := compl_empty_iff.1 <|
      eq_empty_of_forall_notMem fun y hy => (σ (ConnectedComponents.mk ⟨y, hy⟩)).elim0
    obtain ⟨g, hg, -⟩ := h.exists_surfaceGroup hint
    exact ⟨g, by
      rw [Manifold3.SeifertIsotopy.eulerCharacteristic_eq_of_hasEulerChar hg]
      simp⟩
  · exact ⟨g, Manifold3.SeifertIsotopy.eulerCharacteristic_eq_of_hasEulerChar
      (hT.hasEulerChar hb)⟩

/-- The two readings of a map that preserves orientation: on small discs and on small circles. -/
private theorem isOrientationPreservingAt_port {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (h : IsOrientationPreservingAt f p) : Port.IsOrientationPreservingAt f p := by
  obtain ⟨ε, hε, H⟩ := h.exists_sphere_homotopy
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  obtain ⟨F, hF, hne, h0, h1⟩ := H r hr.1 hr.2
  have hr0 : 0 < r⁻¹ := inv_pos.2 hr.1
  have hc : ∀ t : unitInterval, 0 < 1 - (t : ℝ) + t * r⁻¹ := fun t => by
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · rw [← ht]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos ht hr0)
  refine ⟨⟨fun u => ⟨F (0, u), hne _⟩, by fun_prop⟩, h0, ⟨⟨⟨fun q =>
    ⟨(1 - (q.1 : ℝ) + q.1 * r⁻¹) • F q, smul_ne_zero (hc q.1).ne' (hne q)⟩, by fun_prop⟩,
      fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩⟩
  · simp
  · simp [h1, smul_smul, hr.1.ne', Port.sphereToPunctured]

/-- A set in the closed cylinder as a part of the space `Cylinder`. -/
def preimageHomeomorph {P : Set (ℂ × ℝ)} (hP : P ⊆ solidCylinder) : ↥(incl ⁻¹' P) ≃ₜ P where
  toFun p := ⟨incl p, p.2⟩
  invFun p := ⟨toCylinder p, by
    rw [mem_preimage, incl_toCylinder (hP p.2)]
    exact p.2⟩
  left_inv p := Subtype.ext (toCylinder_incl p)
  right_inv p := Subtype.ext (incl_toCylinder (hP p.2))
  continuous_toFun := (continuous_incl.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_toCylinder.comp continuous_subtype_val).subtype_mk _

section Component

variable {B : Set ℂ} (hB : B.Finite) {S S' : DiskCob3 B} {C P : Set (ℂ × ℝ)}
  (hC : IsCobordism S S' C)
include hB hC

/-- A cobordism is locally connected. -/
theorem locallyConnectedSpace_of_isCobordism : LocallyConnectedSpace C := by
  have := (isProperSubmanifold_incl hB hC).locallyPathConnectedSpace
  exact (preimageHomeomorph hC.subset_solidCylinder).isQuotientMap.locallyConnectedSpace

variable (hP : P ∈ pieces C)
include hP

/-- The components of a cobordism are proper surfaces of the closed cylinder. -/
theorem isProperSubmanifold_of_mem_pieces : IsProperSubmanifold 3 2 (incl ⁻¹' P) := by
  have := locallyConnectedSpace_of_isCobordism hB hC
  have hsub := subset_of_mem_pieces hP
  have hO :=
    (isClosed_sdiff_of_mem_pieces hC.isCompact.isClosed hP).isOpen_compl.preimage continuous_incl
  have h0 : incl ⁻¹' C ∩ incl ⁻¹' (C \ P)ᶜ = incl ⁻¹' P ∩ incl ⁻¹' (C \ P)ᶜ := by
    ext p
    refine ⟨fun h => ⟨not_not.1 fun h' => h.2 ⟨h.1, h'⟩, h.2⟩, fun h => ⟨hsub h.1, h.2⟩⟩
  have hp : ∀ p ∈ incl ⁻¹' P, p ∈ incl ⁻¹' (C \ P)ᶜ := fun p hp h => h.2 hp
  exact ⟨by norm_num,
    (isClosed_of_mem_pieces hC.isCompact.isClosed hP).preimage continuous_incl, fun p h =>
      ((isProperSubmanifold_incl hB hC).2.2 p (hsub h)).imp (·.of_inter_eq hO (hp p h) h0)
        (·.of_inter_eq hO (hp p h) h0)⟩

/-- The components of a cobordism are surfaces. -/
theorem isTopologicalManifold_of_mem_pieces : IsTopologicalManifold 2 ↥(incl ⁻¹' P) :=
  have h := isProperSubmanifold_of_mem_pieces hB hC hP
  ⟨inferInstance, inferInstance, fun x => (h.2.2 x x.2).imp (·.exists_chart_subtype h.1 x.2)
    fun h' => ⟨inferInstance, h'.exists_chart_subtype h.1 x.2⟩⟩

/-- The boundary of a component of a cobordism is on the boundary of the cylinder. -/
theorem mem_manifoldBoundary_iff {x : ↥(incl ⁻¹' P)} :
    x ∈ Port.manifoldBoundary 2 ↥(incl ⁻¹' P) ↔ incl x ∉ openCylinder := by
  rw [← mem_boundary_iff, ← (isProperSubmanifold_of_mem_pieces hB hC hP).mem_boundary_subtype_iff
    (k := 2), (isTopologicalManifold_of_mem_pieces hB hC hP).mem_boundary_iff]
  rfl

/-- **The components of a cobordism are orientable.** -/
theorem isOrientableManifold_of_mem_pieces (hB1 : ∀ b ∈ B, ‖b‖ = 1) :
    Port.IsOrientableManifold 2 ↥(incl ⁻¹' P) := by
  have hX := isTopologicalManifold_of_mem_pieces hB hC hP
  have hXp : Port.IsTopologicalManifoldWithBoundary 2 ↥(incl ⁻¹' P) :=
    ⟨inferInstance, inferInstance, hX.exists_halfSpace_chart⟩
  have hsub := subset_of_mem_pieces hP
  have hext : ∀ p ∈ C, p ∈ extended C := fun p hp =>
    (mem_extended (hC.subset_solidCylinder hp)).2 hp
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨A, hA, hAA⟩ := exists_orientedAtlas_of_flat
    L.toHomeomorph.isOpenEmbedding (isClosed_extended hC.isCompact.isClosed)
    fun p hp => hasFlatChartAt_extended hB hB1 hC hp
  -- the inside of the component
  let V : TopologicalSpace.Opens ↥(incl ⁻¹' P) :=
    ⟨{x | incl x ∈ openCylinder}, DiskCob3.isOpen_openCylinder.preimage
      (continuous_incl.comp continuous_subtype_val)⟩
  have : Nonempty V := by
    have : Nonempty ↥(incl ⁻¹' P) := by
      obtain ⟨p, hp⟩ := nonempty_of_mem_pieces hP
      exact ⟨(preimageHomeomorph (hsub.trans hC.subset_solidCylinder)).symm ⟨p, hp⟩⟩
    obtain ⟨x, hx⟩ := hX.exists_notMem_boundary
    rw [(isProperSubmanifold_of_mem_pieces hB hC hP).mem_boundary_subtype_iff, mem_boundary_iff,
      not_not] at hx
    exact ⟨⟨x, hx⟩⟩
  let j : V → ↥(extended C) := fun x => ⟨incl x.1, hext _ (hsub x.1.2)⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp ((continuous_incl.comp (by fun_prop)).subtype_mk _)
      continuous_subtype_val
      (isEmbedding_incl.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)), ?_⟩
    have := locallyConnectedSpace_of_isCobordism hB hC
    convert ((isClosed_sdiff_of_mem_pieces hC.isCompact.isClosed hP).isOpen_compl.inter
      DiskCob3.isOpen_openCylinder).preimage
        (continuous_subtype_val : Continuous (Subtype.val : ↥(extended C) → ℂ × ℝ))
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun h => h.2 x.1.2, x.2⟩
    · rintro ⟨h, h'⟩
      have hq := DiskCob3.openCylinder_subset h'
      have hqP : (q : ℂ × ℝ) ∈ P := not_not.1 fun h0 => h ⟨(mem_extended hq).1 q.2, h0⟩
      exact ⟨⟨⟨toCylinder q, by rwa [mem_preimage, incl_toCylinder hq]⟩, by
        change incl (toCylinder q) ∈ openCylinder
        rwa [incl_toCylinder hq]⟩, Subtype.ext (incl_toCylinder hq)⟩
  let ι := (V.openPartialHomeomorphSubtypeCoe inferInstance).symm.trans
    (hj.toOpenPartialHomeomorph j)
  refine ⟨hXp, {e | ∃ e₀ ∈ A, e = ι.trans e₀}, fun x hx => ?_, ?_⟩
  · have hxV : x ∈ V := not_not.1 fun h => (mem_manifoldBoundary_iff hB hC hP).2 h hx
    obtain ⟨e, he, hxe⟩ := hA (ι x)
    exact ⟨_, ⟨e, he, rfl⟩, by simpa [ι] using hxV, hxe⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
    refine isOrientationPreservingAt_port ((hAA e he e' he' (ι x) ⟨hx.2, hx'.2⟩).congr ?_)
    filter_upwards [(ι.trans e).open_target.mem_nhds ((ι.trans e).map_source hx)] with v hv
    exact congrArg e' (ι.right_inv hv.2).symm

/-- **The components of a cobordism have a genus**, and their homology is of finite type. -/
theorem exists_genus (hB1 : ∀ b ∈ B, ‖b‖ = 1) : (∃ N, IsHomologyFinite P N) ∧
    ∃ g : ℕ, eulerCharacteristic P = 2 - 2 * g - (pieces (border P)).ncard := by
  have hsub := subset_of_mem_pieces hP
  have hPk : IsCompact P :=
    hC.isCompact.of_isClosed_subset (isClosed_of_mem_pieces hC.isCompact.isClosed hP) hsub
  have hPc : IsConnected P := by
    obtain ⟨x, hx, rfl⟩ := hP
    exact isConnected_connectedComponentIn_iff.2 hx
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPk
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hPc
  let e := preimageHomeomorph (hsub.trans hC.subset_solidCylinder)
  have : CompactSpace ↥(incl ⁻¹' P) := e.symm.compactSpace
  have : ConnectedSpace ↥(incl ⁻¹' P) := e.symm.surjective.connectedSpace e.symm.continuous
  have hor := isOrientableManifold_of_mem_pieces hB hC hP hB1
  constructor
  · let _ := hor.1.atlas
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) ↥(incl ⁻¹' P)
    exact ⟨N, hN.of_homeomorph e⟩
  obtain ⟨g, hg⟩ := exists_genus_of_isOrientableManifold hor
  refine ⟨g, ?_⟩
  have hb : ∀ x : ↥(incl ⁻¹' P), x ∈ _root_.Port.manifoldBoundary 2 ↥(incl ⁻¹' P) ↔
      incl x ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun x => by
    rw [mem_manifoldBoundary_iff hB hC hP, openCylinder, solidCylinder, interior_prod_eq,
      interior_closedBall _ one_ne_zero, interior_Icc]
  let e' : ↥(_root_.Port.manifoldBoundary 2 ↥(incl ⁻¹' P)) ≃ₜ border P :=
    { toFun := fun x => ⟨incl x.1, x.1.2, (hb x.1).1 x.2⟩
      invFun := fun p => ⟨e.symm ⟨p, p.2.1⟩, (hb _).2 fun h => p.2.2 (by
        rwa [← show incl (e.symm ⟨p, p.2.1⟩) = p from congrArg Subtype.val (e.apply_symm_apply _)])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun p => Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨p, p.2.1⟩) :)
      continuous_toFun := (continuous_incl.comp (by fun_prop)).subtype_mk _
      continuous_invFun := by fun_prop }
  rw [← eulerCharacteristic_eq_of_homeomorph e, hg, Underlying.card_connectedComponents_eq e']

end Component

end BarNatan.DiscSystem
