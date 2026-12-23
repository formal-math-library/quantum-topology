/-
Cobordisms all of whose components are discs.
-/
import Canon.Lemmas.BarNatan.DiscSystem.Cylinder
import Canon.Lemmas.BarNatan.DiscSystem.Matching
import Canon.Lemmas.BarNatan.DiscSystem.TameDiscs
import Canon.Lemmas.BarNatan.Proofs.FlatDisc
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# Cobordisms made of discs

## Main results

* `BarNatan.DiskCob3.isotopic_of_discs`: two cobordisms with the same edges are isotopic if all
  their components are discs.
-/

open Set Metric Topology TopManifold
open FurtherTheory.TameDisc (Ball isTame_of_isProperSubmanifold)

namespace BarNatan

namespace DiscSystem

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A compact proper submanifold has finitely many components. -/
theorem finite_components {n k : ℕ} [NeZero n] {S : Set M} (h : IsProperSubmanifold n k S)
    (hS : IsCompact S) : (connectedComponentIn S '' S).Finite := by
  choose! W hW hxW hc using fun x (hx : x ∈ S) => h.exists_isOpen_isPreconnected_inter hx
  obtain ⟨t, ht, hSt⟩ := hS.elim_nhds_subcover W fun x hx => (hW x hx).mem_nhds (hxW x hx)
  refine ((t.finite_toSet).image (connectedComponentIn S)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hSt hy)
  refine ⟨x, hx, (connectedComponentIn_eq ?_)⟩
  exact (hc x (ht x hx)).subset_connectedComponentIn ⟨ht x hx, hxW x (ht x hx)⟩ inter_subset_left
    ⟨hy, hyx⟩

/-- The rim of a locally flat disc is connected. -/
theorem isConnected_inter_boundary {D : Set M} (hD : IsProperSubmanifold 3 2 D)
    (d : D ≃ₜ closedBall (0 : ℂ) 1) : IsConnected (D ∩ boundary 3 M) := by
  have h : D ∩ boundary 3 M = (fun z : sphere (0 : ℂ) 1 =>
      (d.symm ⟨z, sphere_subset_closedBall z.2⟩ : M)) '' univ := by
    have key : ∀ x : D, (x : M) ∈ boundary 3 M ↔ ‖(d x : ℂ)‖ = 1 := fun x => by
      rw [← hD.mem_boundary_subtype_iff (k := 2), ← preimage_boundary d,
        boundary_complexClosedBall]
      rfl
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      exact ⟨⟨d ⟨x, hx⟩, mem_sphere_zero_iff_norm.2 ((key ⟨x, hx⟩).1 hxb)⟩, mem_univ _, by simp⟩
    · rintro ⟨z, -, rfl⟩
      exact ⟨Subtype.coe_prop _, (key _).2 (by
        rw [d.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 z.2)⟩
  have hs : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one
  have : ConnectedSpace (sphere (0 : ℂ) 1) := isConnected_iff_connectedSpace.1 hs
  rw [h]
  exact isConnected_univ.image _ (by fun_prop)

/-- Disjoint locally flat discs of a ball with the same rims are carried onto each other by a
homeomorphism that fixes the boundary. -/
theorem exists_homeomorph_discs (e : M ≃ₜ Ball) {n : ℕ} {D D' : Fin n → Set M}
    (hD : ∀ i, IsProperSubmanifold 3 2 (D i)) (k : ∀ i, D i ≃ₜ closedBall (0 : ℂ) 1)
    (hD' : ∀ i, IsProperSubmanifold 3 2 (D' i)) (k' : ∀ i, D' i ≃ₜ closedBall (0 : ℂ) 1)
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hd' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (h : ∀ i, D i ∩ boundary 3 M = D' i ∩ boundary 3 M) :
    ∃ H : M ≃ₜ M, (∀ x ∈ boundary 3 M, H x = x) ∧ ∀ i, H '' D i = D' i := by
  have hb : ∀ x : Ball, e.symm x ∈ boundary 3 M ↔ ‖x.1‖ = 1 := fun x => by
    rw [← preimage_boundary e, mem_preimage, e.apply_symm_apply, boundary_closedBall]
    rfl
  obtain ⟨u, hu, huD⟩ := FurtherTheory.TameDisc.exists_homeomorph_image_eq_of_rim_eq
    (fun i => isTame_of_isProperSubmanifold ((hD i).image_homeomorph e)
      ((e.image _).symm.trans (k i)))
    (fun i => isTame_of_isProperSubmanifold ((hD' i).image_homeomorph e)
      ((e.image _).symm.trans (k' i)))
    (fun i j hij => (disjoint_image_iff e.injective).2 (hd hij))
    (fun i j hij => (disjoint_image_iff e.injective).2 (hd' hij)) fun i => by
      ext y
      change FurtherTheory.TameDisc.ofSphere y ∈ e '' D i ↔
        FurtherTheory.TameDisc.ofSphere y ∈ e '' D' i
      have hy := (hb _).2 (FurtherTheory.TameDisc.norm_ofSphere y)
      have := Set.ext_iff.1 (h i) (e.symm (FurtherTheory.TameDisc.ofSphere y))
      rw [mem_inter_iff, mem_inter_iff, and_iff_left hy, and_iff_left hy] at this
      rwa [e.image_eq_preimage_symm, e.image_eq_preimage_symm]
  refine ⟨(e.trans u).trans e.symm, fun x hx => ?_, fun i => ?_⟩
  · rw [← preimage_boundary e, mem_preimage, boundary_closedBall] at hx
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hu _ hx, e.symm_apply_apply]
  · have : (e.trans u).trans e.symm '' D i = e.symm '' (u '' (e '' D i)) := by
      rw [image_image, image_image]
      rfl
    rw [this, huD, e.image_symm, e.injective.preimage_image]

/-! ### The closed cylinder -/

/-- The closed cylinder as a part of space. -/
noncomputable def cylinderHomeomorph : Cylinder ≃ₜ CylinderCobordism.solidCylinder where
  toFun p := ⟨incl p, incl_mem p⟩
  invFun p := toCylinder p
  left_inv := toCylinder_incl
  right_inv p := Subtype.ext (incl_toCylinder p.2)
  continuous_toFun := continuous_incl.subtype_mk _
  continuous_invFun := continuous_toCylinder.comp continuous_subtype_val

/-- The closed cylinder is a ball. -/
theorem nonempty_cylinder_homeomorph : Nonempty (Cylinder ≃ₜ Ball) := by
  obtain ⟨e, -⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ × ℝ)
    (F := EuclideanSpace ℝ (Fin 3)) (by simp [Complex.finrank_real_complex])
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (0 : ℝ) 1))
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
      exact ⟨(0, 1 / 2), mem_ball_self one_pos, by norm_num⟩)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _)
    (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, mem_ball_self one_pos⟩)
  exact ⟨cylinderHomeomorph.trans e⟩

/-- The boundary of the closed cylinder. -/
theorem mem_boundary_cylinder {p : Cylinder} :
    p ∈ boundary 3 Cylinder ↔ incl p ∉ DiskCob3.openCylinder := by
  have h1 : ‖(p.1 : ℂ)‖ < 1 ↔ ‖(p.1 : ℂ)‖ ≠ 1 :=
    (mem_closedBall_zero_iff.1 p.1.2).lt_iff_ne
  rw [boundary_closedBall_prod_unitInterval, incl, DiskCob3.mem_openCylinder, h1,
    unitInterval.coe_pos, unitInterval.pos_iff_ne_zero, unitInterval.coe_lt_one,
    unitInterval.lt_one_iff_ne_one]
  simp only [mem_ofPred_eq]
  tauto

/-- A homeomorphism of the closed cylinder that fixes the boundary is an isotopy. -/
theorem isotopic_of_homeomorph (H : Cylinder ≃ₜ Cylinder) (hH : ∀ p ∈ boundary 3 Cylinder, H p = p)
    {C C' : Set (ℂ × ℝ)} (hC : C ⊆ CylinderCobordism.solidCylinder)
    (hC' : C' ⊆ CylinderCobordism.solidCylinder) (h : H '' (incl ⁻¹' C) = incl ⁻¹' C') :
    DiskCob3.Isotopic C C' := by
  have hc : IsClosed CylinderCobordism.solidCylinder := isClosed_closedBall.prod isClosed_Icc
  have ho : IsClosed DiskCob3.openCylinderᶜ := DiskCob3.isOpen_openCylinder.isClosed_compl
  have hu : CylinderCobordism.solidCylinder ∪ DiskCob3.openCylinderᶜ = univ :=
    eq_univ_of_forall fun p => (em (p ∈ DiskCob3.openCylinder)).imp
      (fun h => DiskCob3.openCylinder_subset h) id
  have hb : ∀ p : CylinderCobordism.solidCylinder,
      (p : ℂ × ℝ) ∈ DiskCob3.openCylinderᶜ ↔ toCylinder p ∈ boundary 3 Cylinder := fun p => by
    rw [mem_boundary_cylinder, incl_toCylinder p.2]
    rfl
  obtain ⟨F, hF1, hF2⟩ := exists_homeomorph_of_closedCover hc ho hu hc ho hu
    ((cylinderHomeomorph.symm.trans H).trans cylinderHomeomorph) (Homeomorph.refl _)
    (fun p => by
      rw [hb, hb]
      change _ ↔ toCylinder (incl (H (toCylinder p))) ∈ _
      rw [toCylinder_incl]
      exact (Set.ext_iff.1 (preimage_boundary H) (toCylinder p)).symm)
    fun p h1 h2 => by
      change incl (H (toCylinder p)) = p
      rw [hH _ ((hb ⟨p, h1⟩).1 h2), incl_toCylinder h1]
  refine DiskCob3.isotopic_iff.2 ⟨F, fun p hp => hF2 ⟨p, hp⟩, ?_⟩
  have hF : ∀ p : Cylinder, F (incl p) = incl (H p) := fun p => by
    refine (hF1 ⟨incl p, incl_mem p⟩).trans ?_
    change incl (H (toCylinder (incl p))) = _
    rw [toCylinder_incl]
  have hr : ∀ {A : Set (ℂ × ℝ)}, A ⊆ CylinderCobordism.solidCylinder → incl '' (incl ⁻¹' A) = A :=
    fun {A} hA => image_preimage_eq_of_subset fun p hp => ⟨toCylinder p, incl_toCylinder (hA hp)⟩
  rw [← hr hC, ← hr hC', ← h, image_image, image_image]
  exact image_congr fun p _ => hF p

end DiscSystem

namespace DiskCob3

open DiscSystem

variable {B : Set ℂ} {S S' : DiskCob3 B} {C C' : Set (ℂ × ℝ)}

/-- The components of a surface in the closed cylinder. -/
theorem image_incl_connectedComponentIn (hC : C ⊆ CylinderCobordism.solidCylinder) {p : Cylinder}
    (hp : incl p ∈ C) :
    incl '' connectedComponentIn (incl ⁻¹' C) p = connectedComponentIn C (incl p) := by
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image incl
      continuous_incl.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem incl (mem_connectedComponentIn hp))
        (image_subset_iff.2 (connectedComponentIn_subset _ _))
  · have h : incl '' (incl ⁻¹' connectedComponentIn C (incl p)) = connectedComponentIn C (incl p) :=
      image_preimage_eq_of_subset fun q hq =>
        ⟨toCylinder q, incl_toCylinder (hC (connectedComponentIn_subset _ _ hq))⟩
    conv_lhs => rw [← h]
    refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn hp)
      (preimage_mono (connectedComponentIn_subset _ _)))
    rw [← isEmbedding_incl.isInducing.isPreconnected_image, h]
    exact isPreconnected_connectedComponentIn

/-- A component of a cobordism that is a disc is one in the closed cylinder. -/
theorem nonempty_homeomorph_incl (hC : C ⊆ CylinderCobordism.solidCylinder)
    (h : ∀ p ∈ C, Nonempty (connectedComponentIn C p ≃ₜ closedBall (0 : ℂ) 1)) {p : Cylinder}
    (hp : incl p ∈ C) : Nonempty (connectedComponentIn (incl ⁻¹' C) p ≃ₜ closedBall (0 : ℂ) 1) :=
  (h _ hp).map ((isEmbedding_incl.homeomorphImage _).trans
    (Homeomorph.setCongr (image_incl_connectedComponentIn hC hp))).trans

/-- Cobordisms with the same edges agree on the boundary of the cylinder. -/
theorem IsCobordism.mem_iff_of_notMem (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C')
    {p : ℂ × ℝ} (hp : p ∉ openCylinder) : p ∈ C ↔ p ∈ C' := by
  obtain ⟨z, t⟩ := p
  by_cases hs : (z, t) ∈ CylinderCobordism.solidCylinder
  · obtain ⟨hz, h0, h1⟩ := EmbeddedCob3.mem_solidCylinder.1 hs
    rcases h1.eq_or_lt with rfl | h1
    · obtain ⟨ε, hε, h⟩ := hC.exists_top
      obtain ⟨ε', hε', h'⟩ := hC'.exists_top
      rw [h z 1 (by linarith) le_rfl, h' z 1 (by linarith) le_rfl]
    rcases h0.eq_or_lt with rfl | h0
    · obtain ⟨ε, hε, h⟩ := hC.exists_bottom
      obtain ⟨ε', hε', h'⟩ := hC'.exists_bottom
      rw [h z 0 le_rfl hε, h' z 0 le_rfl hε']
    have hz1 : ‖z‖ = 1 := hz.eq_of_not_lt fun h => hp (mem_openCylinder.2 ⟨h, h0, h1⟩)
    obtain ⟨r, hr, h⟩ := hC.exists_radial
    obtain ⟨r', hr', h'⟩ := hC'.exists_radial
    rw [h z t (by linarith) hz h0.le h1.le, h' z t (by linarith) hz h0.le h1.le]
  · exact iff_of_false (fun h => hs (hC.subset_solidCylinder h))
      fun h => hs (hC'.subset_solidCylinder h)

/-- **The disc lemma.**  Two cobordisms with the same edges are isotopic if all their components are
discs. -/
theorem isotopic_of_discs (hB : B.Finite) (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C')
    (h : ∀ p ∈ C, Nonempty (connectedComponentIn C p ≃ₜ closedBall (0 : ℂ) 1))
    (h' : ∀ p ∈ C', Nonempty (connectedComponentIn C' p ≃ₜ closedBall (0 : ℂ) 1)) :
    Isotopic C C' := by
  have hK : incl ⁻¹' C ∩ boundary 3 Cylinder = incl ⁻¹' C' ∩ boundary 3 Cylinder := by
    ext p
    exact and_congr_left fun hp => hC.mem_iff_of_notMem hC' (mem_boundary_cylinder.1 hp)
  have hD := isProperSubmanifold_incl hB hC
  have hD' := isProperSubmanifold_incl hB hC'
  have k := fun (p : Cylinder) (hp : incl p ∈ C) =>
    (nonempty_homeomorph_incl hC.subset_solidCylinder h hp).some
  have k' := fun (p : Cylinder) (hp : incl p ∈ C') =>
    (nonempty_homeomorph_incl hC'.subset_solidCylinder h' hp).some
  obtain ⟨n, x, hx, hd, hd', hu, hu', hr⟩ := exists_matching hK
    (fun p hp => isConnected_inter_boundary (hD.connectedComponentIn p) (k p hp))
    (fun p hp => isConnected_inter_boundary (hD'.connectedComponentIn p) (k' p hp))
    (finite_components hD (hC.isCompact.isClosed.preimage continuous_incl).isCompact)
  have hx' : ∀ i, incl (x i) ∈ C' := fun i => (hK ▸ hx i : x i ∈ incl ⁻¹' C' ∩ _).1
  obtain ⟨e⟩ := nonempty_cylinder_homeomorph
  obtain ⟨H, hH, hHD⟩ := exists_homeomorph_discs e (fun i => hD.connectedComponentIn (x i))
    (fun i => k _ (hx i).1) (fun i => hD'.connectedComponentIn (x i)) (fun i => k' _ (hx' i))
    hd hd' hr
  refine isotopic_of_homeomorph H hH hC.subset_solidCylinder hC'.subset_solidCylinder ?_
  rw [← hu, ← hu', image_iUnion]
  exact iUnion_congr hHD

end DiskCob3

end BarNatan
