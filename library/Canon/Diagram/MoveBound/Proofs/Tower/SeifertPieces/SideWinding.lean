/-
A torus with a side off the boundary has dependent windings.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Domain
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledSeparation
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.TorusLevel
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# A side without boundary

Let `P` be a compact manifold in space and `F` an inner torus of it, one of whose sides holds no
point of the frontier of `P`.  The closure of that side is a compact connected manifold in space
bounded by the torus alone, so one class of the torus normally generates its group, and the
windings of any two maps of `P` to the circle are dependent on the torus.

## Main results

* `LowDimensionalTopology.Tower.exists_oriented_collar_of_side`: the collar with the side below it.
* `LowDimensionalTopology.Tower.toAdd_mul_eq_of_side`: the windings are dependent.
-/

open Set Function Topology TopManifold
open NormalSurfaces.TorusUniqueness (IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A bounded open connected set of space whose closure adds only points of the core of a collar
lies on one side of that collar. -/
theorem exists_oriented_collar_of_side {e : (Circle × Circle) × ℝ → E3} (he : IsOpenEmbedding e)
    {C : Set E3} (hC : IsOpen C) (hne : C.Nonempty) (hcpt : IsCompact (closure C))
    (hdisj : ∀ x, e (x, 0) ∉ C) (hcl : closure C ⊆ C ∪ range fun x => e (x, 0))
    (hside : ∀ H ⊆ range e, IsPreconnected H → (∀ x, e (x, 0) ∉ H) → (H ∩ C).Nonempty → H ⊆ C) :
    ∃ e' : (Circle × Circle) × ℝ → E3, IsOpenEmbedding e' ∧ (∀ x, e' (x, 0) = e (x, 0)) ∧
      ∀ p, e' p ∈ closure C ↔ p.2 ≤ 0 := by
  set A := e '' (univ ×ˢ Iio (0 : ℝ))
  set B := e '' (univ ×ˢ Ioi (0 : ℝ))
  have hpre : ∀ I : Set ℝ, IsPreconnected I → IsPreconnected (e '' (univ ×ˢ I)) := fun I hI =>
    (isPreconnected_univ.prod hI).image e he.continuous.continuousOn
  have hA : (A ∩ C).Nonempty → A ⊆ C := hside A (image_subset_range _ _) (hpre _ isPreconnected_Iio)
    fun x ⟨q, hq, h⟩ => by simp [he.injective h] at hq
  have hB : (B ∩ C).Nonempty → B ⊆ C := hside B (image_subset_range _ _) (hpre _ isPreconnected_Ioi)
    fun x ⟨q, hq, h⟩ => by simp [he.injective h] at hq
  -- not both sides
  have hboth : ¬ (A ⊆ C ∧ B ⊆ C) := fun ⟨ha, hb⟩ => by
    have hall : C ∪ range e = closure C := by
      refine Subset.antisymm (union_subset subset_closure ?_) fun z hz =>
        (hcl hz).imp_right fun ⟨x, hx⟩ => ⟨(x, 0), hx⟩
      rintro _ ⟨⟨x, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact subset_closure (ha ⟨(x, t), ⟨trivial, h⟩, rfl⟩)
      · have h0 : ((x, 0) : (Circle × Circle) × ℝ) ∈ closure (univ ×ˢ Iio (0 : ℝ)) := by
          rw [closure_prod_eq, closure_univ, closure_Iio]
          exact ⟨trivial, mem_Iic.2 le_rfl⟩
        exact closure_mono ha (image_closure_subset_closure_image he.continuous ⟨_, h0, rfl⟩)
      · exact subset_closure (hb ⟨(x, t), ⟨trivial, h⟩, rfl⟩)
    have huniv : closure C = univ :=
      IsClopen.eq_univ ⟨isClosed_closure, hall ▸ hC.union he.isOpen_range⟩ hne.closure
    exact noncompact_univ E3 (huniv ▸ hcpt)
  -- some side
  obtain ⟨z, hz, hzC⟩ : ∃ z ∈ closure C, z ∉ C := by
    by_contra h
    push Not at h
    have huniv : closure C = univ :=
      IsClopen.eq_univ ⟨isClosed_closure, (subset_closure.antisymm h : C = closure C) ▸ hC⟩
        hne.closure
    exact noncompact_univ E3 (huniv ▸ hcpt)
  obtain ⟨x₀, rfl⟩ := (hcl hz).resolve_left hzC
  obtain ⟨_, ⟨⟨x, t⟩, rfl⟩, hwC⟩ :=
    mem_closure_iff.1 hz _ he.isOpen_range (mem_range_self (f := e) (x₀, 0))
  obtain ⟨e', he', he0, hbelow, habove⟩ : ∃ e' : (Circle × Circle) × ℝ → E3, IsOpenEmbedding e' ∧
      (∀ y, e' (y, 0) = e (y, 0)) ∧ (∀ y, ∀ s < 0, e' (y, s) ∈ C) ∧
        ∀ y, ∀ s > 0, e' (y, s) ∉ C := by
    rcases lt_trichotomy t 0 with h | rfl | h
    · have ha := hA ⟨_, ⟨(x, t), ⟨trivial, h⟩, rfl⟩, hwC⟩
      exact ⟨e, he, fun y => rfl, fun y s hs => ha ⟨(y, s), ⟨trivial, hs⟩, rfl⟩, fun y s hs hC' =>
        hboth ⟨ha, hB ⟨_, ⟨(y, s), ⟨trivial, hs⟩, rfl⟩, hC'⟩⟩⟩
    · exact absurd hwC (hdisj x)
    · have hb := hB ⟨_, ⟨(x, t), ⟨trivial, h⟩, rfl⟩, hwC⟩
      refine ⟨e ∘ Prod.map id Neg.neg,
        he.comp (((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding),
        fun y => by simp, fun y s hs => hb ⟨(y, -s), ⟨trivial, mem_Ioi.2 (neg_pos.2 hs)⟩, rfl⟩,
        fun y s hs hC' =>
          hboth ⟨hA ⟨_, ⟨(y, -s), ⟨trivial, mem_Iio.2 (neg_lt_zero.2 hs)⟩, rfl⟩, hC'⟩, hb⟩⟩
  refine ⟨e', he', he0, fun ⟨y, s⟩ => ⟨fun hy => not_lt.1 fun hs => ?_, fun hs => ?_⟩⟩
  · rcases hcl hy with hy | ⟨y', hy'⟩
    · exact habove y s hs hy
    · exact hs.ne (congrArg Prod.snd (he'.injective ((he0 y').trans hy')))
  · have h : ((y, s) : (Circle × Circle) × ℝ) ∈ closure (univ ×ˢ Iio (0 : ℝ)) := by
      rw [closure_prod_eq, closure_univ, closure_Iio]
      exact ⟨trivial, mem_Iic.2 hs⟩
    refine closure_mono ?_ (image_closure_subset_closure_image he'.continuous ⟨_, h, rfl⟩)
    rintro _ ⟨⟨y', s'⟩, ⟨-, hs'⟩, rfl⟩
    exact hbelow y' s' hs'

/-- **A side without boundary makes the windings dependent.** -/
theorem toAdd_mul_eq_of_side {P : Set E3} (hc : IsCompact P) (hman : IsTopologicalManifold 3 P)
    {F : Set P} (hF : IsInnerTorus F) {q : P} (hq : q ∉ F)
    (hmiss : ∀ p ∈ connectedComponentIn Fᶜ q, (p : E3) ∉ frontier P) (f φ : C(P, Circle)) (y : F)
    (u v : FundamentalGroup F y) :
    let W (g : C(P, Circle)) := (circleHom g (y : P)).comp
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, P)) y)
    (W f u).toAdd * (W φ v).toAdd = (W f v).toAdd * (W φ u).toAdd := by
  intro W
  obtain ⟨⟨c, hco, -, hcF⟩, -⟩ := hF
  set C₀ := connectedComponentIn Fᶜ q
  let e : (Circle × Circle) × ℝ → E3 := fun p => c p
  have he : IsOpenEmbedding e := isOpenEmbedding_of_injective
    (continuous_subtype_val.comp hco.continuous) (Subtype.val_injective.comp hco.injective)
  -- the side in space
  have := hman.locallyPathConnectedSpace
  have hFclosed : IsClosed F :=
    hcF ▸ (isCompact_range (hco.continuous.comp (by fun_prop))).isClosed
  have hC₀ : IsOpen C₀ := hFclosed.isOpen_compl.connectedComponentIn
  let C : Set E3 := Subtype.val '' C₀
  have hC : IsOpen C := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have hint : (p : E3) ∈ interior P := by
      by_contra h
      exact hmiss p hp ⟨subset_closure p.2, h⟩
    obtain ⟨U, hU, hUC⟩ := hC₀.mem_nhds hp |> (mem_nhds_subtype P p C₀).1
    refine Filter.mem_of_superset (Filter.inter_mem hU (mem_interior_iff_mem_nhds.1 hint)) ?_
    exact fun w ⟨hwU, hwP⟩ => ⟨⟨w, hwP⟩, hUC hwU, rfl⟩
  have hCP : closure C ⊆ P :=
    closure_minimal (image_subset_iff.2 fun p _ => p.2) hc.isClosed
  have hcpt : IsCompact (closure C) := hc.of_isClosed_subset isClosed_closure hCP
  have hdisj : ∀ x, e (x, 0) ∉ C := fun x ⟨p, hp, hpe⟩ =>
    connectedComponentIn_subset _ _ hp
      (hcF.subset ⟨x, Subtype.ext hpe.symm⟩)
  have hcl : closure C ⊆ C ∪ range fun x => e (x, 0) := fun z hz => by
    by_cases hzF : (⟨z, hCP hz⟩ : P) ∈ F
    · obtain ⟨x, hx⟩ := hcF.symm.subset hzF
      exact Or.inr ⟨x, congrArg Subtype.val hx⟩
    · left
      have hz' : (⟨z, hCP hz⟩ : P) ∈ closure C₀ := closure_subtype.2 hz
      obtain ⟨w, hw, hwC⟩ := mem_closure_iff.1 hz' _
        hFclosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hzF)
      have hzC : (⟨z, hCP hz⟩ : P) ∈ C₀ := by
        rw [show C₀ = connectedComponentIn Fᶜ w from connectedComponentIn_eq hwC,
          ← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hzF
      exact ⟨_, hzC, rfl⟩
  have hside : ∀ H ⊆ range e, IsPreconnected H → (∀ x, e (x, 0) ∉ H) → (H ∩ C).Nonempty →
      H ⊆ C := fun H hH hHpre hH0 hHC w hw => by
    obtain ⟨_, hwH, p, hp, rfl⟩ := hHC
    have hHP : H ⊆ range (Subtype.val : P → E3) := fun z hz => by
      obtain ⟨r, rfl⟩ := hH hz
      exact mem_range_self _
    have hpre : IsPreconnected (Subtype.val ⁻¹' H : Set P) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
        inter_eq_left.2 hHP]
      exact hHpre
    have hsub : (Subtype.val ⁻¹' H : Set P) ⊆ C₀ := by
      rw [show C₀ = connectedComponentIn Fᶜ p from connectedComponentIn_eq hp]
      refine hpre.subset_connectedComponentIn hwH ?_
      intro r hz hr
      obtain ⟨x, rfl⟩ := hcF.symm.subset hr
      exact hH0 x hz
    obtain ⟨r, rfl⟩ := hHP hw
    exact ⟨r, hsub hw, rfl⟩
  obtain ⟨e', he', he0, hiff⟩ := exists_oriented_collar_of_side he hC
    ⟨q, q, mem_connectedComponentIn hq, rfl⟩ hcpt hdisj hcl hside
  -- the closure is a manifold bounded by the torus
  have hfr : frontier (closure C) ⊆ range fun x => e' (x, 0) := fun z hz => by
    have hz' : z ∈ frontier C := frontier_closure_subset hz
    rw [hC.frontier_eq] at hz'
    obtain ⟨x, hx⟩ := (hcl hz'.1).resolve_left hz'.2
    exact ⟨x, (he0 x).trans hx⟩
  let E : Unit → Circle × Circle × ℝ → E3 := fun _ => e' ∘ (Homeomorph.prodAssoc _ _ _).symm
  have hE : ∀ i, IsOpenEmbedding (E i) := fun _ =>
    he'.comp (Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding
  have hEside : ∀ i p, E i p ∈ closure C ↔ p.2.2 ≤ 0 := fun i p => hiff _
  have hEfr : frontier (closure C) ⊆
      ⋃ i, range fun x : Circle × Circle => E i (x.1, x.2, 0) :=
    hfr.trans (subset_iUnion (fun i => range fun x : Circle × Circle => E i (x.1, x.2, 0)) ())
  have hmanS : IsTopologicalManifold 3 (closure C) :=
    Manifold3.CompressibleTorus.isTopologicalManifold_of_collars
      (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) hE hEside hEfr
  have hfrS : frontier (closure C) = range fun x => e (x, 0) := by
    rw [Manifold3.CompressibleTorus.frontier_eq_levels hE hEside hEfr]
    exact (iUnion_const _).trans (congrArg range (funext fun x => he0 x))
  have hS : IsConnected (closure C) :=
    (IsConnected.image ⟨⟨q, mem_connectedComponentIn hq⟩, isPreconnected_connectedComponentIn⟩ _
      continuous_subtype_val.continuousOn).closure
  have htorus : Nonempty (frontier (closure C) ≃ₜ Circle × Circle) :=
    ⟨((Homeomorph.setCongr hfrS).trans
      (he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.symm)⟩
  -- the torus lies in the closure
  have hFS : ∀ z : F, ((z : P) : E3) ∈ closure C := fun z => by
    obtain ⟨x, hx⟩ := hcF.symm.subset z.2
    exact isClosed_closure.frontier_subset (hfrS ▸ ⟨x, congrArg Subtype.val hx⟩)
  let i : C(F, closure C) := ⟨fun z => ⟨_, hFS z⟩, by fun_prop⟩
  let j : C(closure C, P) := ⟨inclusion hCP, continuous_inclusion hCP⟩
  have key : ∀ (g : C(P, Circle)) w,
      W g w = circleHom (g.comp j) (i y) (FundamentalGroup.map i y w) := fun g w => by
    rw [circleHom_comp, ← FundamentalGroup.map_comp_apply]
    rfl
  rw [key, key, key, key]
  exact toAdd_circleHom_mul_eq hcpt hS hmanS htorus _ _ _ _ _

end LowDimensionalTopology.Tower

end
