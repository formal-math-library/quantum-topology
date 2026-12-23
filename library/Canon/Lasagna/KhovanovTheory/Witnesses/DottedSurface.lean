/-
Surfaces with dots: connectedness and the Euler characteristic.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.Decomposition.Euler
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.StatementNotions.CabledColimit.Pieces
import Canon.Models.StatementNotions.DotSlide.DiscFill
import Canon.Models.StatementNotions.DotSlide.Pairs

/-!
# Surfaces with dots

A connected surface stays connected when its dots, which are input balls, are taken out, and each of
them lowers the Euler characteristic by one.

## Main results

* `Lasagna.Diagram.HasDots.isPreconnected`.
* `Lasagna.Diagram.HasDots.eulerCharacteristic_eq`.
-/

open scoped Manifold ContDiff
open Metric Set AlgebraicTopology StatementNotions
open FloerLinks.ColouringTheory (compactSpace_carrier continuous_sphereMap)

noncomputable section

namespace Lasagna

variable {ι : Type} [Finite ι] {T : SphereLink} {E : Diagram (fun _ : ι => roundUnknot) T}
  {S : Set (EuclideanSpace ℝ (Fin 4))}

/-- The flat disc is compact. -/
theorem isCompact_dotDisc : IsCompact dotDisc := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).of_isClosed_subset ?_
    fun x hx => mem_closedBall_zero_iff.2 hx.1
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))

/-- A dot covers a compact part of the surface. -/
theorem Diagram.HasDots.isClosed_dot (hE : E.HasDots S) (i : ι) :
    IsClosed ((E.ball i).image ∩ S) := by
  obtain ⟨U, -, hU, hs, -⟩ := (E.ball i).exists_open'
  rw [Ball.image, hE.1 i]
  exact (isCompact_dotDisc.image_of_continuousOn (hs.continuousOn.mono fun x hx =>
    hU (mem_closedBall_zero_iff.2 hx.1))).isClosed

/-- **A connected surface stays connected when its dots are taken out.** -/
theorem Diagram.HasDots.isPreconnected (hE : E.HasDots S) (hS : IsPreconnected S) :
    IsPreconnected E.surface.carrier := by
  classical
  have := Fintype.ofFinite ι
  have := (compactSpace_carrier E.surface).1
  have hsub : E.surface.carrier ⊆ S := hE.2.trans_subset sdiff_subset
  have hcl : IsClosed E.surface.carrier := (isCompact_iff_compactSpace.2 this).isClosed
  have key (s : Finset ι) :
      IsPreconnected (E.surface.carrier ∪ ⋃ i ∈ (sᶜ : Finset ι), (E.ball i).image ∩ S) := by
    induction s using Finset.induction_on with
    | empty =>
      convert hS using 1
      refine subset_antisymm (union_subset hsub (iUnion₂_subset fun i _ => inter_subset_right))
        fun x hx => ?_
      by_cases h : x ∈ ⋃ i, (E.ball i).toFun '' Metric.ball 0 1
      · obtain ⟨i, h⟩ := mem_iUnion.1 h
        exact Or.inr (mem_biUnion (by simp) ⟨image_mono ball_subset_closedBall h, hx⟩)
      · exact Or.inl (hE.2.superset ⟨hx, h⟩)
    | insert i s hi ih =>
      have hsphere : (E.surface.carrier ∪ ⋃ j ∈ ((insert i s)ᶜ : Finset ι), (E.ball j).image ∩ S) ∩
          ((E.ball i).image ∩ S) = (E.ball i).sphereMap '' roundUnknot.carrier := by
        rw [← E.inter_image' i, union_inter_distrib_right, union_eq_left.2]
        · exact subset_antisymm (inter_subset_inter_right _ inter_subset_left)
            fun x hx => ⟨hx.1, hx.2, hsub hx.1⟩
        · rintro x ⟨hx, hxi⟩
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
          refine absurd hxi.1 (disjoint_left.1 (E.disjoint' fun h => ?_) hxj.1)
          simp [h] at hj
      refine isPreconnected_of_union (Q := (E.ball i).image ∩ S)
        (hcl.union (isClosed_biUnion_finset fun j _ => hE.isClosed_dot j)) (hE.isClosed_dot i)
        ?_ ?_ ?_
      · have hc : sᶜ = insert i (insert i s)ᶜ := by
          rw [Finset.compl_insert, Finset.insert_erase (Finset.mem_compl.2 hi)]
        rwa [union_assoc, union_comm (⋃ j ∈ _, _), ← Finset.set_biUnion_insert i _ fun j =>
          (E.ball j).image ∩ S, ← hc]
      · rw [hsphere]
        exact isPreconnected_roundUnknot.1.image _ (continuous_sphereMap _).continuousOn
      · rw [hsphere]
        exact isPreconnected_roundUnknot.2.image _
  simpa using key Finset.univ

/-- **Every dot lowers the Euler characteristic by one.** -/
theorem Diagram.HasDots.eulerCharacteristic_eq (hE : E.HasDots S) {n : ℕ} (e : Fin n ≃ ι) :
    eulerCharacteristic S = eulerCharacteristic E.surface.carrier + n := by
  obtain ⟨V, hV, -⟩ := exists_flatDiscDiagram
  obtain ⟨S₁, _, _, _, _, _, o₁, i₁, -, hi₁, hinj₁, -, -, -, -, hcar₁, hbdy₁, -⟩ :=
    V.surface.exists_parametrization'
  obtain ⟨S₂, _, _, _, _, _, o₂, i₂, -, hi₂, hinj₂, -, -, -, -, hcar₂, hbdy₂, -⟩ :=
    E.surface.exists_parametrization'
  have := isCompact_iff_compactSpace.1 (ShiftedTheory.isCompact_carrier roundUnknot)
  obtain ⟨N, hN, hK⟩ := roundUnknot.exists_isHomologyFinite_carrier
  have hinj (i : ι) : InjOn (E.ball i).toFun (closedBall 0 1) := by
    obtain ⟨U, -, hU, -, hUi, -⟩ := (E.ball i).exists_open'
    exact hUi.mono hU
  have hball (i : ι) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (E.ball i).sphereMap p ∈ (E.ball i).image := ⟨p, sphere_subset_closedBall p.2, rfl⟩
  -- the collar of the disc
  have hr₁ : i₁ '' (𝓡∂ 2).boundary S₁ = range (fun y : roundUnknot.carrier =>
      ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) := by
    rw [← hbdy₁, V.boundary_eq', iUnion_of_empty, union_empty, image_eq_range]
    rfl
  obtain ⟨c₁, hc₁, hc₁K⟩ := Manifold.exists_collar_of_isClosed_image o₁ hi₁.continuous hinj₁
    (a := fun y : roundUnknot.carrier =>
      ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) hr₁.superset
    (by rw [hr₁, sdiff_self]; exact isClosed_empty)
  -- the collar of the surface at the dots
  have hr₂ : i₂ '' (𝓡∂ 2).boundary S₂ = Subtype.val '' T.carrier ∪
      range (fun q : Fin n × roundUnknot.carrier => (E.ball (e q.1)).sphereMap q.2) := by
    rw [← hbdy₂, E.boundary_eq']
    refine congrArg₂ _ rfl (subset_antisymm (iUnion_subset fun i => ?_) ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(e.symm i, ⟨p, hp⟩), congrArg (fun i => (E.ball i).sphereMap p) (e.apply_symm_apply i)⟩
    · rintro _ ⟨q, rfl⟩
      exact mem_iUnion.2 ⟨e q.1, q.2, q.2.2, rfl⟩
  obtain ⟨c₂, hc₂, hc₂K⟩ := Manifold.exists_collar_of_isClosed_image o₂ hi₂.continuous hinj₂
    (a := fun q : Fin n × roundUnknot.carrier => (E.ball (e q.1)).sphereMap q.2)
    (continuous_prod_of_discrete_left.2 fun b =>
      (continuous_sphereMap (E.ball (e b))).comp continuous_subtype_val)
    (fun q q' h => by
      obtain ⟨b, y⟩ := q
      obtain ⟨b', y'⟩ := q'
      obtain rfl : b = b' := by
        by_contra hb
        exact disjoint_left.1 (E.disjoint' (e.injective.ne hb)) (hball (e b) y)
          (mem_of_eq_of_mem h (hball (e b') y'))
      exact Prod.ext rfl (Subtype.ext (Subtype.ext (hinj (e b) (sphere_subset_closedBall y.1.2)
        (sphere_subset_closedBall y'.1.2) h))))
    (hr₂.superset.trans' subset_union_right)
    (by
      rw [hr₂, union_sdiff_right, sdiff_eq_left.2]
      · exact ((ShiftedTheory.isCompact_carrier T).image continuous_subtype_val).isClosed
      · refine disjoint_left.2 ?_
        rintro _ ⟨p, -, rfl⟩ ⟨q, hq⟩
        exact (mem_ball_zero_iff.1 (E.image_subset' _ (hball (e q.1) q.2))).ne
          ((congrArg norm hq).trans (mem_sphere_zero_iff_norm.1 p.2)))
  -- the two parts of the surface
  have hdisc (s : S₁) : i₁ s ∈ dotDisc := hV.subset (hcar₁.superset (mem_range_self s))
  have hsub : E.surface.carrier ⊆ S := hE.2.trans_subset sdiff_subset
  have hmem (s : S₁) : i₁ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_closedBall_zero_iff.2 (hdisc s).1
  let j₂ : S₂ → S := fun s => ⟨i₂ s, hsub (hcar₂.superset (mem_range_self s))⟩
  let j₁ : Fin n × S₁ → S := fun q => ⟨(E.ball (e q.1)).toFun (i₁ q.2),
    ((hE.1 (e q.1)).superset ⟨_, hdisc q.2, rfl⟩).2⟩
  let r : EuclideanHalfSpace 1 × Fin n × roundUnknot.carrier ≃ₜ
      Fin n × EuclideanHalfSpace 1 × roundUnknot.carrier :=
    { toFun := fun q => (q.2.1, q.1, q.2.2)
      invFun := fun q => (q.2.1, q.1, q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S₁
  obtain ⟨n₂, f₂⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S₂
  have hj₁ : Continuous j₁ := continuous_prod_of_discrete_left.2 fun b => by
    obtain ⟨U, -, hU, hs, -⟩ := (E.ball (e b)).exists_open'
    exact ((hs.continuousOn.mono fun x hx => hU (mem_closedBall_zero_iff.2 hx.1)).comp_continuous
      hi₁.continuous hdisc).subtype_mk _
  have key := eulerCharacteristic_add_of_collars (X := S) hc₂
    ((Topology.IsOpenEmbedding.id.prodMap hc₁).comp r.isOpenEmbedding) (j₁ := j₂) (j₂ := j₁)
    (hi₂.continuous.subtype_mk _) hj₁ (fun a b h => hinj₂ (congrArg Subtype.val h))
    (fun q q' h => ?_) (eq_univ_of_forall fun x => ?_) (fun a q => ⟨fun h => ?_, ?_⟩)
    f₂ (f₁.fin_prod n).1 (hN.fin_prod n).1
  · have h₁ : eulerCharacteristic S₁ = 1 := (eulerCharacteristic_eq_of_homeomorph
      ((hi₁.continuous.isClosedEmbedding hinj₁).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (hcar₁.symm.trans hV)))).trans DotSlide.eulerCharacteristic_flatDisc
    rw [(hN.fin_prod n).2, hK, mul_zero, add_zero, (f₁.fin_prod n).2, h₁, mul_one] at key
    rw [key, eulerCharacteristic_eq_of_homeomorph
      ((hi₂.continuous.isClosedEmbedding hinj₂).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hcar₂.symm))]
  · obtain ⟨b, s⟩ := q
    obtain ⟨b', s'⟩ := q'
    have h' : (E.ball (e b)).toFun (i₁ s) = (E.ball (e b')).toFun (i₁ s') := congrArg Subtype.val h
    obtain rfl : b = b' := by
      by_contra hb
      exact disjoint_left.1 (E.disjoint' (e.injective.ne hb)) ⟨_, hmem s, rfl⟩
        (mem_of_eq_of_mem h' ⟨_, hmem s', rfl⟩)
    exact Prod.ext rfl (hinj₁ (hinj (e b) (hmem s) (hmem s') h'))
  · by_cases hx : (x : EuclideanSpace ℝ (Fin 4)) ∈ ⋃ i, (E.ball i).toFun '' Metric.ball 0 1
    · obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy, hxy⟩ := (hE.1 i).subset ⟨image_mono ball_subset_closedBall hx, x.2⟩
      obtain ⟨s, rfl⟩ := hcar₁.subset (hV.superset hy)
      exact Or.inr ⟨(e.symm i, s), Subtype.ext ((congrArg (fun i => (E.ball i).toFun (i₁ s))
        (e.apply_symm_apply i)).trans hxy)⟩
    · obtain ⟨s, hs⟩ := hcar₂.subset (hE.2.superset ⟨x.2, hx⟩)
      exact Or.inl ⟨s, Subtype.ext hs⟩
  · obtain ⟨b, s⟩ := q
    have h' : i₂ a = (E.ball (e b)).toFun (i₁ s) := congrArg Subtype.val h
    obtain ⟨p, hp, hpa⟩ := (E.inter_image' (e b)).subset
      ⟨hcar₂.superset (mem_range_self a), mem_of_eq_of_mem h' ⟨_, hmem s, rfl⟩⟩
    refine ⟨(b, ⟨p, hp⟩), hinj₂ (hpa.symm.trans (hc₂K (b, ⟨p, hp⟩)).symm), Prod.ext rfl (hinj₁ ?_)⟩
    exact (hinj (e b) (hmem s) (sphere_subset_closedBall p.2) (h'.symm.trans hpa.symm)).trans
      (hc₁K ⟨p, hp⟩).symm
  · rintro ⟨y, rfl, rfl⟩
    refine Subtype.ext ((hc₂K y).trans ?_)
    exact congrArg (E.ball (e y.1)).toFun (hc₁K y.2).symm

end Lasagna

end
