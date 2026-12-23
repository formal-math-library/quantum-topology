/-
Annular surgery keeps the Euler characteristic and adds boundary circles.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Injective
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# The Euler characteristic and the rim of an annular surgery

The surgered surface is the old one less an open band up to homeomorphism, so it has the same
Euler characteristic; its rim is the old one with the ends of the new annuli.

## Main results

* `Manifold3.AnnularSlab.hasEulerChar_of_surgered`
* `Manifold3.AnnularSlab.lt_of_isSurfaceOfType`
-/

noncomputable section

open Set Function Topology unitInterval
open scoped ContinuousMap Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M]

namespace AnnularSlab

variable {S : Set M} (A : AnnularSlab S)

/-- The band of the slab in the surface, parametrised. -/
def traceMap : Circle × Ioo (-1 : ℝ) 1 → S := fun p => ⟨A.map (p.1, 1, p.2), (A.mem_iff _).2 rfl⟩

/-- The band is open in the surface and embedded. -/
theorem isOpenEmbedding_traceMap : IsOpenEmbedding A.traceMap := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 (A.isEmbedding.comp ?_), ?_⟩
  · exact IsEmbedding.of_leftInverse (f := fun q : Circle × I × Ioo (-1 : ℝ) 1 => (q.1, q.2.2))
      (fun p => rfl) (by fun_prop) (by fun_prop)
  · convert A.isOpen_band 1 using 1
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact (A.map_mem_band_iff u v).2 (abs_lt.2 v.2)
    · rintro ⟨⟨u, r, v⟩, ⟨hr, -⟩, h⟩
      obtain rfl : r = 1 := hr
      exact ⟨(u, v), Subtype.ext h⟩

/-- A strip of an open band has Euler characteristic zero. -/
private theorem hasEulerChar_strip {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    Canon.HasEulerChar ↥{p : Circle × Ioo (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo a b} 0 := by
  have : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  exact (Canon.hasEulerChar_circle.prod_contractible (Y := Ioo a b)).of_homeomorph
    { toFun := fun p => ⟨(p.1, ⟨p.2, ha.trans_lt p.2.2.1, p.2.2.2.trans_le hb⟩), p.2.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The old surface has the Euler characteristic of the surgered one. -/
theorem hasEulerChar_of_surgered [T2Space M] [CompactSpace M] (hS : IsClosed S) {χ : ℤ}
    (h : Canon.HasEulerChar A.surgered χ) : Canon.HasEulerChar S χ := by
  obtain ⟨κ, -⟩ := A.exists_homeomorph_cut hS
  obtain ⟨e, -⟩ := A.exists_homotopyEquiv_compl_core
  let K : Set S := Subtype.val ⁻¹' range A.core
  have hK : IsClosed K := (isCompact_range A.core.continuous).isClosed.preimage (by fun_prop)
  have hU : Canon.HasEulerChar ↥(Kᶜ) χ := (h.of_homeomorph κ).of_homotopyEquiv e
  let g := A.isOpenEmbedding_traceMap
  have hV : Canon.HasEulerChar ↥(range A.traceMap) 0 := by
    refine ((hasEulerChar_strip (a := -1) (b := 1) le_rfl le_rfl (by norm_num)).of_homeomorph
      (g.isEmbedding.homeomorphImage _)).of_homeomorph (Homeomorph.setCongr ?_)
    rw [show {p : Circle × Ioo (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (-1 : ℝ) 1} = univ from
      eq_univ_of_forall fun p => p.2.2, image_univ]
  have hUV : Canon.HasEulerChar ↥(Kᶜ ∩ range A.traceMap) (0 + 0) := by
    let W : Set ℝ → Set (Circle × Ioo (-1 : ℝ) 1) := fun J => {p | (p.2 : ℝ) ∈ J}
    have hWo : ∀ a b, IsOpen (W (Ioo a b)) := fun a b => isOpen_Ioo.preimage (by fun_prop)
    refine ((Canon.HasEulerChar.union (hWo (-1) 0) (hWo 0 1) (disjoint_left.2 fun p hp hp' =>
      lt_asymm hp.2 hp'.1) (hasEulerChar_strip le_rfl zero_le_one (by norm_num))
      (hasEulerChar_strip (by norm_num) le_rfl one_pos)).of_homeomorph
        (g.isEmbedding.homeomorphImage _)).of_homeomorph (Homeomorph.setCongr ?_)
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun h0 => ?_, mem_range_self p⟩
      have h0' : (p.2 : ℝ) = 0 := (A.map_mem_range_core_iff _ _).1 h0
      rcases hp with hp | hp
      · exact hp.2.ne h0'
      · exact hp.1.ne' h0'
    · rintro ⟨hx, p, rfl⟩
      refine ⟨p, ?_, rfl⟩
      have hne : (p.2 : ℝ) ≠ 0 := fun h0 => hx ((A.map_mem_range_core_iff _ _).2 h0)
      exact hne.lt_or_gt.imp (fun h => ⟨p.2.2.1, h⟩) fun h => ⟨h, p.2.2.2⟩
  have hcov : Kᶜ ∪ range A.traceMap = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨u, hu⟩ := hx
      exact .inr ⟨(u, ⟨0, by norm_num⟩), Subtype.ext hu⟩
    · exact .inl hx
  simpa using Canon.HasEulerChar.of_cover hK.isOpen_compl g.isOpen_range hcov hU hV hUV

/-- The surgered surface has more boundary circles than the old one. -/
theorem lt_of_isSurfaceOfType [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hS : Canon.IsSmoothTwoSidedSurface S)
    (hT : Canon.IsSmoothTwoSidedSurface A.surgered) {g b g' b' : ℕ}
    (hSt : Canon.IsSurfaceOfType g b S) (hTt : Canon.IsSurfaceOfType g' b' A.surgered) :
    b < b' := by
  classical
  let X := Canon.manifoldBoundary 2 S
  let Y := Canon.manifoldBoundary 2 A.surgered
  obtain ⟨eX⟩ := hSt.boundaryComponents
  obtain ⟨eY⟩ := hTt.boundaryComponents
  have hmem : ∀ y : Y, (y : M) ∈ S ∩ Canon.manifoldBoundary 3 M ∨
      (y : M) ∈ A.annulus '' {q | q.2.2 = 0} := fun y =>
    A.surgered_inter_boundary.subset ⟨y.1.2, (hT.mem_boundary_iff y.1).1 y.2⟩
  have hdisj : ∀ q, q.2.2 = 0 → A.annulus q ∉ S := fun q hq h =>
    zero_ne_one (hq.symm.trans ((A.mem_iff _).1 h))
  let φ : Y → ConnectedComponents X ⊕ Unit := fun y =>
    if h : (y : M) ∈ S then
      .inl (ConnectedComponents.mk ⟨⟨y, h⟩, (hS.mem_boundary_iff _).2
        ((hT.mem_boundary_iff y.1).1 y.2)⟩)
    else .inr ()
  let P : Set Y := {y | (y : M) ∈ S}
  have hP : IsClopen P := by
    refine ⟨hS.1.preimage (by fun_prop), ?_⟩
    have hc : IsClosed (A.annulus '' {q | q.2.2 = 0}) :=
      ((isClosed_eq (by fun_prop) continuous_const).isCompact.image A.continuous_annulus).isClosed
    convert (hc.preimage (f := fun y : Y => (y : M)) (by fun_prop)).isOpen_compl using 1
    ext y
    exact ⟨fun h ⟨q, hq, he⟩ => hdisj q hq (he ▸ h), fun h => ((hmem y).resolve_right h).1⟩
  have hφ : Continuous φ := by
    refine continuousOn_univ.1 (union_compl_self P ▸
      ContinuousOn.union_of_isOpen ?_ ?_ hP.2 hP.1.isOpen_compl)
    · let j : P → X := fun z => ⟨⟨(z.1 : M), (z.2 : (z.1 : M) ∈ S)⟩,
        (hS.mem_boundary_iff _).2 ((hT.mem_boundary_iff z.1.1).1 z.1.2)⟩
      have hj : Continuous j :=
        ((by fun_prop : Continuous fun z : P => (z.1 : M)).subtype_mk _).subtype_mk _
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr (continuous_inl.comp
        (ConnectedComponents.continuous_coe.comp hj)) fun z => ?_)
      have hz : ((z.1 : A.surgered) : M) ∈ S := z.2
      show _ = φ z.1
      simp only [φ, dif_pos hz]
      rfl
    · exact continuousOn_const.congr fun y hy => dif_neg hy
  have hsurj : Surjective φ := by
    rintro (c | ⟨⟩)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      have hxb := (hS.mem_boundary_iff x.1).1 x.2
      have hx := A.surgered_inter_boundary.symm.subset (.inl ⟨x.1.2, hxb⟩)
      exact ⟨⟨⟨x, hx.1⟩, (hT.mem_boundary_iff _).2 hx.2⟩, dif_pos x.1.2⟩
    · have hx := A.surgered_inter_boundary.symm.subset
        (.inr ⟨(true, 1, 0), rfl, rfl⟩)
      exact ⟨⟨⟨_, hx.1⟩, (hT.mem_boundary_iff _).2 hx.2⟩, dif_neg (hdisj (true, 1, 0) rfl)⟩
  have hlift : Surjective hφ.connectedComponentsLift := fun c => by
    obtain ⟨y, hy⟩ := hsurj c
    exact ⟨ConnectedComponents.mk y, by rw [hφ.connectedComponentsLift_apply_coe, hy]⟩
  have hle := Fintype.card_le_of_surjective
    (Equiv.sumCongr eX (Equiv.refl Unit) ∘ hφ.connectedComponentsLift ∘ eY.symm)
    ((Equiv.surjective _).comp (hlift.comp eY.symm.surjective))
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hle
  omega

end AnnularSlab

end Manifold3

end
