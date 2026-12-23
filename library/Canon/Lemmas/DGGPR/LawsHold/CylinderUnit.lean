/-
Identity cylinders are units for the gluing of decorated cobordisms coloured by a category.
-/
import Canon.Lemmas.CGP.Stretch
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.Operations.Cylinder

/-!
# Identity cylinders are units

A decorated cobordism is diffeomorphic to one whose graph is straight in a long part of a collar,
and that one is a gluing of itself with the model identity cylinder at that end.  Hence gluing an
identity cylinder to either end changes nothing.

## Main results

* `DGGPR.DecoratedCobordism.refl_gluing`: the left unit law.
* `DGGPR.DecoratedCobordism.gluing_refl`: the right unit law.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Manifold
open CGP (cylinderPoint)

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace CobordismGraph

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool}
  {P : Set (MarkedPoint C F)} {ε : ℝ}

/-- A straight part can be stretched beyond the length `3` by an identification of the bordism
with itself. -/
theorem IsStraightBelow.exists_long {G : CobordismGraph (S := S) (S' := S') W}
    (hS : G.IsStraightBelow c top P ε) (hε : 0 < ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    (hequiv : ∀ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (Φ : ℝ → ℝ) (δ : ℝ),
      0 < δ → (∀ t, t ≤ δ → Φ t = t) → W.orientation.Preserves W.orientation ψ →
        (∀ w, ψ w = collarTwist c Φ w) → CGP.IsBordismEquiv W W ψ) :
    ∃ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
      (hψ : CGP.IsBordismEquiv W W ψ) (ε' : ℝ), 3 < ε' ∧
        (G.map ψ hψ).IsStraightBelow c top P ε' := by
  obtain ⟨Φ, hm, hdpos, h0, h3, hR⟩ := CGP.exists_stretch hε
  have hz : Φ 0 = 0 := h0 0 (by linarith)
  let ψ := collarTwistOfDiffeomorph hc hinj Φ hm hz hR
  have hψ : CGP.IsBordismEquiv W W ψ := hequiv ψ Φ (ε / 4) (by linarith) h0
    (W.orientation.preserves_collarTwistOfDiffeomorph hc hinj Φ hm hz _) fun _ => rfl
  refine ⟨ψ, hψ, Φ ε, (h3 _ le_rfl).trans_lt (hm (half_lt_self hε)),
    hS.map hε hc hinj ψ hψ hm (fun t => ⟨deriv Φ t, hdpos t,
      (Φ.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt⟩) hz fun u hu x => ?_⟩
  show collarTwist c Φ _ = _
  rw [collarTwist_apply hinj, halfLineMap_mk _ hu]

end CobordismGraph

namespace DecoratedCobordism

variable {S T : DecoratedSurface C}

/-- Carrying the graph along an identification of the bordism with itself gives a diffeomorphic
decorated cobordism. -/
theorem isDiffeomorphic_map (M : DecoratedCobordism S T)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.toBordismB.carrier)
    (hψ : CGP.IsBordismEquiv M.toBordismB M.toBordismB ψ) :
    M.IsDiffeomorphic ⟨M.toBordismB, M.graph.map ψ hψ, M.weight⟩ :=
  ⟨ψ, hψ, (M.graph.figure_map ψ hψ).symm, rfl⟩

/-- The points of a model identity cylinder. -/
theorem mem_support_model {n : ℕ} (D : MarkTubes S n) (z : (BordismB.cylinder S.surface).carrier) :
    z ∈ D.graph.support ↔ CGP.cylinderProj S.surface z ∈ MarkedPoint.pt '' S.marks :=
  mem_support_iff_of_isCylinderMap (M := ⟨BordismB.cylinder S.surface, D.graph, 0⟩)
    (CGP.isCylinderMap_cylinder S.surface) D.figure_graph (image_id _) z

/-- An interior point of the cylinder is not on an end. -/
theorem cylinderPoint_ne {F : ClosedOrientedManifold 2} {t a : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ha : a = 0 ∨ a = 1) (x y : F.carrier) : cylinderPoint F a y ≠ cylinderPoint F t x := by
  intro h
  rcases ha with rfl | rfl
  · exact ht.1.ne (CGP.cylinderPoint_inj F ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) h).1
  · exact ht.2.ne' (CGP.cylinderPoint_inj F ⟨zero_le_one, le_rfl⟩ (Ioo_subset_Icc_self ht) h).1

/-- **The left unit law.**  A gluing of an identity cylinder and `M` is diffeomorphic to `M`. -/
theorem refl_gluing {I : DecoratedCobordism S S} {M X : DecoratedCobordism S T}
    (hI : I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (h : I.IsGluing M X) : X.IsDiffeomorphic M := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  set W := M.toBordismB
  set c := W.inCollar
  obtain ⟨ε₀, hε₀, hS₀⟩ := M.graph.exists_isStraightBelow_inCollar
  obtain ⟨ψ, hψ, ε, hε, hS⟩ := hS₀.exists_long hε₀ W.isLocalDiffeomorph_inCollar
    W.injective_inCollar fun φ Φ δ hδ hΦ ho hv => by
    refine ⟨ho, ⟨δ, hδ, fun p hp => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩
    · rw [hv]
      exact collarTwist_apply_of_eq W.injective_inCollar (hΦ _ (le_of_lt hp))
    · rw [hv]
      exact collarTwist_of_notMem_range
        (fun h => Set.disjoint_right.1 W.disjoint_range ⟨p, rfl⟩ h) _
  set M' : DecoratedCobordism S T := ⟨W, M.graph.map ψ hψ, M.weight⟩
  set I₀ : DecoratedCobordism S S := ⟨BordismB.cylinder S.surface, D.graph, 0⟩
  have hI₀ : I₀.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
    ⟨BordismB.cylinderDiffeomorph S.surface, CGP.isCylinderMap_cylinder S.surface,
      D.figure_graph, rfl⟩
  suffices hg : I₀.IsGluing M' M' from
    (h.isDiffeomorphic_congr (hI.isDiffeomorphic hI₀) (M.isDiffeomorphic_map ψ hψ) hg).trans
      (M.isDiffeomorphic_map ψ hψ).symm
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hm, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id (zero_lt_one (α := ℝ))
  have hj := BordismB.isGluing_cylinder_left W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) (fun _ => rfl) (fun _ => rfl) hβ Φ hm hΦ0
    fun t ht => hΦR t (by linarith)
  set jC := c ∘ fun w => (halfLineMk (β (BordismB.cylinderDiffeomorph S.surface w).1),
    (BordismB.cylinderDiffeomorph S.surface w).2)
  have hΦd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt Φ d t := fun t => by
    have hd : HasDerivAt Φ (deriv Φ t) t :=
      (Φ.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt
    have hd' : HasDerivAt Φ.symm (deriv Φ.symm (Φ t)) (Φ t) :=
      (Φ.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
    refine ⟨_, (hm.monotone.deriv_nonneg).lt_of_ne fun h0 => ?_, hd⟩
    have h1 := (hd'.comp t hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (Φ.symm_apply_apply s).symm : (id : ℝ → ℝ) =ᶠ[𝓝 t] _)
    rw [← h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id t).unique h1)
  have hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      jC (cylinderPoint S.surface t x) = collarLine c false (β t, x) := fun t ht x => by
    simp [jC, collarLine, CGP.cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ ht, outward]
  obtain ⟨hsupp, hfig, hsq⟩ := hS.absorb hε W.isLocalDiffeomorph_inCollar W.injective_inCollar
    (s := Φ) (γ := β) hm hΦd (by rw [hΦ0 0 zero_le_one, zero_add])
    (fun t ht => hΦR t (by linarith))
    (fun t _ => ⟨_, hβ.deriv_pos t, (hβ.contDiff.differentiable (by simp) t).hasDerivAt⟩)
    (fun t ht => by simpa [outward] using ⟨hβ.nonneg ht.1, hβ.le_one ht.2⟩)
    (by
      rw [image_Ioo_of_hasDerivAt hβ.strictMono (fun t => ⟨_, hβ.deriv_pos t,
        (hβ.contDiff.differentiable (by simp) t).hasDerivAt⟩) zero_le_one, hβ.apply_zero,
        hβ.apply_one]
      simp [outward, Set.Ioo])
    (jC := jC) hjC
    (fun t ht x => (hj.isLocalDiffeomorphAt_left _ fun h0 => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h0
      exact cylinderPoint_ne ht (Or.inr rfl) x y
        ((CGP.cylinder_outEnd_eq S.surface y).symm.trans hy.symm)).mdifferentiableAt (by simp))
    (fun u hu x => (hj.isLocalDiffeomorphAt_right _ fun ⟨q, hq, e⟩ => by
      rw [W.injective_inCollar e] at hq
      exact hu.ne ((halfLineCoord_mk_of_nonneg hu.le).symm.trans hq).symm).mdifferentiableAt
        (by simp))
    hj.range_union D.graph.support (mem_support_model D)
  have hseam : range (jC ∘ I₀.toBordismB.outEnd) =
      range fun x => c (halfLineMk 1, x) := congrArg range (funext fun x => by
    show jC ((BordismB.cylinder S.surface).outEnd x) = _
    rw [CGP.cylinder_outEnd_eq, hjC 1 ⟨zero_le_one, le_rfl⟩, hβ.apply_one]
    simp [collarLine, outward])
  obtain ⟨b, hb, hL⟩ := S.isLagrangian
  refine ⟨jC, collarTwist c Φ, hj, hsupp, ?_, ?_, b, hb, ?_⟩
  · rw [hseam, show I₀.graph.figure = _ from D.figure_graph]
    convert hfig using 2
    show (BordismFigure.map jC (verticalFigure S (cylinderPoint S.surface))).1 = _
    exact congrArg (fun A => (BordismFigure.map jC (A, (∅ : Set _))).1)
      (verticalFigure_fst S (cylinderPoint S.surface))
  · rw [show I₀.graph.figure = _ from D.figure_graph]
    refine hsq.trans ?_
    show _ = _ '' (∅ : Set _) ∪ _
    rw [image_empty, empty_union]
  · have hcm : CGP.IsCylinderMap (BordismB.cylinder S.surface)
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (BordismB.cylinderDiffeomorph S.surface) :=
      CGP.isCylinderMap_cylinder S.surface
    have hpush : (BordismB.cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian := by
      rw [hcm.pushLagrangian_eq_iff S.lagrangian S.lagrangian]
      rw [show (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
            C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier from rfl,
        AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id]
    show M.weight = 0 + M.weight -
      b.maslovIndexB ((BordismB.cylinder S.surface).pushLagrangian S.lagrangian) _ _
    rw [hpush, LinearMap.BilinForm.maslovIndex_eq_zero_of_isotropic b hL.1, sub_zero, zero_add]

/-- **The right unit law.**  A gluing of `M` and an identity cylinder is diffeomorphic to `M`. -/
theorem gluing_refl {I : DecoratedCobordism T T} {M X : DecoratedCobordism S T}
    (hI : I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞))
    (h : M.IsGluing I X) : X.IsDiffeomorphic M := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes T
  set W := M.toBordismB
  set c := W.outCollar
  obtain ⟨ε₀, hε₀, hS₀⟩ := M.graph.exists_isStraightBelow_outCollar
  obtain ⟨ψ, hψ, ε, hε, hS⟩ := hS₀.exists_long hε₀ W.isLocalDiffeomorph_outCollar
    W.injective_outCollar fun φ Φ δ hδ hΦ ho hv => by
    refine ⟨ho, ⟨1, one_pos, fun p _ => ?_⟩, ⟨δ, hδ, fun p hp => ?_⟩⟩
    · rw [hv]
      exact collarTwist_of_notMem_range
        (fun h => Set.disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) _
    · rw [hv]
      exact collarTwist_apply_of_eq W.injective_outCollar (hΦ _ (le_of_lt hp))
  set M' : DecoratedCobordism S T := ⟨W, M.graph.map ψ hψ, M.weight⟩
  set I₀ : DecoratedCobordism T T := ⟨BordismB.cylinder T.surface, D.graph, 0⟩
  have hI₀ : I₀.IsMappingCylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) :=
    ⟨BordismB.cylinderDiffeomorph T.surface, CGP.isCylinderMap_cylinder T.surface,
      D.figure_graph, rfl⟩
  suffices hg : M'.IsGluing I₀ M' from
    (h.isDiffeomorphic_congr (M.isDiffeomorphic_map ψ hψ) (hI.isDiffeomorphic hI₀) hg).trans
      (M.isDiffeomorphic_map ψ hψ).symm
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hj := BordismB.isGluing_collarTwist_cylinderToOutCollar W (BordismB.cylinder T.surface)
    (BordismB.cylinderDiffeomorph T.surface) hσ hβ (fun _ => rfl) (fun _ => rfl)
  set jC := BordismB.cylinderToOutCollar W (BordismB.cylinder T.surface)
    (BordismB.cylinderDiffeomorph T.surface) β
  have hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      jC (cylinderPoint T.surface t x) = collarLine c true (β t - 1, x) := fun t ht x => by
    simp [jC, BordismB.cylinderToOutCollar, collarLine, c, CGP.cylinderDiffeomorph_cylinderPoint,
      projIcc_of_mem _ ht, outward]
  have hβd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt (fun t => β t - 1) d t := fun t =>
    ⟨_, hβ.deriv_pos t, ((hβ.contDiff.differentiable (by simp) t).hasDerivAt).sub_const 1⟩
  obtain ⟨hsupp, hfig, hsq⟩ := hS.absorb hε W.isLocalDiffeomorph_outCollar W.injective_outCollar
    (s := σ) (γ := fun t => β t - 1) hσ.strictMono
    (fun t => ⟨_, hσ.deriv_pos t, (hσ.contDiff.differentiable (by simp) t).hasDerivAt⟩)
    hσ.apply_zero hσ.eq_self (fun t _ => hβd t)
    (fun t ht => by
      simp only [outward, if_true, mem_Icc]
      exact ⟨by linarith [hβ.le_one ht.2], by linarith [hβ.nonneg ht.1]⟩)
    (by
      rw [image_Ioo_of_hasDerivAt (fun a b h => sub_lt_sub_right (hβ.strictMono h) 1) hβd
        zero_le_one, hβ.apply_zero, hβ.apply_one]
      ext v
      simp only [outward, if_true, mem_ofPred_eq, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
    (jC := jC) hjC
    (fun t ht x => (hj.isLocalDiffeomorphAt_right _ fun h0 => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h0
      exact cylinderPoint_ne ht (Or.inl rfl) x y
        ((CGP.cylinder_inEnd_eq T.surface y).symm.trans hy.symm)).mdifferentiableAt (by simp))
    (fun u hu x => (hj.isLocalDiffeomorphAt_left _ fun ⟨q, hq, e⟩ => by
      rw [W.injective_outCollar e] at hq
      exact hu.ne ((halfLineCoord_mk_of_nonneg hu.le).symm.trans hq).symm).mdifferentiableAt
        (by simp))
    ((union_comm _ _).trans hj.range_union) D.graph.support (mem_support_model D)
  have hseam : range (collarTwist c σ ∘ W.outEnd) = range fun x => c (halfLineMk 1, x) :=
    congrArg range (funext fun x => by
      show collarTwist c σ (c (halfLineMk 0, x)) = _
      rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ le_rfl, hσ.apply_zero])
  obtain ⟨b, hb, hL⟩ := T.isLagrangian
  refine ⟨collarTwist c σ, jC, hj, ?_, ?_, ?_, b, hb, ?_⟩
  · exact hsupp.trans (union_comm _ _)
  · rw [hseam, show I₀.graph.figure = _ from D.figure_graph, union_comm]
    convert hfig using 2
    show (BordismFigure.map jC (verticalFigure T (cylinderPoint T.surface))).1 = _
    exact congrArg (fun A => (BordismFigure.map jC (A, (∅ : Set _))).1)
      (verticalFigure_fst T (cylinderPoint T.surface))
  · rw [show I₀.graph.figure = _ from D.figure_graph]
    refine hsq.trans ?_
    show _ = _ ∪ _ '' (∅ : Set _)
    rw [image_empty, union_empty]
  · have hcm : CGP.IsCylinderMap (BordismB.cylinder T.surface)
        (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) (BordismB.cylinderDiffeomorph T.surface) :=
      CGP.isCylinderMap_cylinder T.surface
    have hpull : (BordismB.cylinder T.surface).pullLagrangian T.lagrangian = T.lagrangian := by
      rw [hcm.pullLagrangian_eq T.lagrangian]
      rw [show (⟨Diffeomorph.refl (𝓡 2) T.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).continuous⟩ :
            C(T.surface.carrier, T.surface.carrier)) = ContinuousMap.id T.surface.carrier from rfl,
        AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id]
    show M.weight = M.weight + 0 -
      b.maslovIndexB _ _ ((BordismB.cylinder T.surface).pullLagrangian T.lagrangian)
    rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right b _ hL.1, sub_zero,
      add_zero]

end DecoratedCobordism

end DGGPR

end
