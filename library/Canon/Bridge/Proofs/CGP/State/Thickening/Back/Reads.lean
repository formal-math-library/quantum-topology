/-
Every cobordism of the other part of the library between images of surfaces reads one of this library.
-/
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Cobordism
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Pictured
import Canon.Lemmas.CGP.Union.Figure

/-!
# Every cobordism between images of surfaces is a reading

A cobordism of the other part of the library between images of decorated surfaces is diffeomorphic to one
with adapted collars, which reads the decorated cobordism of any of its readings in space.

## Main results

* `CGP.FaceReading.isFollowedBy_cobordismGraph`: the graph follows the drawn graph.
* `CGP.FaceReading.isReading_cobordism`: the cobordism reads the one of its reading in space.
* `CGP.exists_isReading`: **every cobordism is diffeomorphic to a reading**.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.EmbeddedRibbonGraph (readVec)
open RibbonGraphB (level unitSquare openCube outward)
open QuantumGroup.UnrolledSl2
open AlgebraicTopology

noncomputable section

namespace CGP

open Canon (collarModel differential)

/-- The model vector space of a cobordism. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
/-- Euclidean three-space, written as in the collar model. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin (2 + 1))

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}

/-- Minus the class in this library goes back to the class of the cobordism. -/
theorem omega_eq_neg_map (W : Canon.DecoratedCobordism S.toOther S'.toOther)
    {G : CobordismGraph (S := S) (S' := S')
      (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism)}
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image)
    (j : C(W.Complement, ↥(G.support)ᶜ)) (hj : MapsTo j (Subtype.val ⁻¹' W.basePoints) G.basePoints)
    (hjp : ∀ p, (BordismB.ofOtherDiffeomorph W.bordism).symm (j p).1 = p.1) :
    W.omega = -Canon.RelativeCohomologyOne.map j hj
      (relativeCohomology.equivOther (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (classBack W hG)) := by
  rw [equivOther_classBack, map_neg]
  refine Eq.trans ?_ (neg_neg (Canon.RelativeCohomologyOne.map j hj
    (Canon.RelativeCohomologyOne.map (backCompl W hG) (mapsTo_backCompl W hG) W.omega))).symm
  rw [Canon.RelativeCohomologyOne.map_map,
    Canon.RelativeCohomologyOne.map_congr (show (backCompl W hG).comp j = ContinuousMap.id _ from
      ContinuousMap.ext fun p => Subtype.ext (hjp p)) _ (mapsTo_id _)]
  exact (Canon.RelativeCohomologyOne.map_id _).symm

namespace FaceReading

variable {W : Canon.DecoratedCobordism S.toOther S'.toOther} (F : FaceReading W)

omit F in
/-- Every parameter of a strand has the core point, and the data read in space, of a parameter in
the unit interval. -/
theorem exists_Icc_parameter (e : W.graph.Strand) {t : ℝ} (ht : t ∈ W.graph.domain e) :
    ∃ s ∈ Icc (0 : ℝ) 1, W.graph.curve e t = W.graph.curve e s ∧
      ∀ {f : W.Carrier → ℝ × ℝ × ℝ} {D : Set W.Carrier} (h : W.graph.IsReading f D),
        h.strand e t = h.strand e s ∧ deriv (h.strand e) t = deriv (h.strand e) s ∧
          h.vectors e t = h.vectors e s ∧ h.framing e t = h.framing e s := by
  rcases e with i | i
  · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, congrArg (·.proj)
      (RibbonSkein.OtherBridge.periodic_eq_fract (W.graph.isFramedLinkBand.periodic i) t),
      fun {f D} h => ?_⟩
    have hd : Function.Periodic (deriv (h.strand (Sum.inl i))) 1 := fun u => by
      rw [← deriv_comp_add_const (h.strand (Sum.inl i)) 1 u]
      exact congrArg (deriv · u) (funext (h.periodic i).1)
    exact ⟨RibbonSkein.OtherBridge.periodic_eq_fract (h.periodic i).1 t,
      RibbonSkein.OtherBridge.periodic_eq_fract hd t,
      RibbonSkein.OtherBridge.periodic_eq_fract (h.periodic i).2 t,
      RibbonSkein.OtherBridge.periodic_eq_fract (h.periodic_framing i) t⟩
  · exact ⟨t, ht, rfl, fun h => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The differential of the inverse at a point of a strand takes the band vector read in space to
the band vector. -/
theorem mfderiv_inverse_band (h : F.spaceNhd.Nonempty) (e : W.graph.Strand) {t : ℝ}
    (ht : t ∈ W.graph.domain e) (hint : (collarModel 2).IsInteriorPoint (W.graph.curve e t)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2) (F.inverse h) (F.isReading.strand e t)
      (F.isReading.vectors e t) = (W.graph.band e t).2 := by
  refine (congrArg _ (F.isReading.vectors_eq e ht)).trans ?_
  rw [F.isReading.strand_eq e ht]
  exact F.mfderiv_inverse h ⟨F.isReading.image_subset (W.graph.curve_mem e ht), hint⟩ _

variable (hI : W.HasAdaptedInCollar) (hO : W.HasAdaptedCollar)
  (K : W.graph.openGraph.Colouring (WeightModuleB r))
  (hK : ∀ e, K.ribbon (W.graph.ribbonEquiv e) = Bridge.ofOtherObj (W.graph.strandColour e))
  (hlab : ∀ c, ((Bridge.transfer r).labelling K).lab c = W.graph.label c)

/-- The identity of the manifold back to the other part of the library, after the embedding. -/
theorem mfderiv_symm_chart (h : F.spaceNhd.Nonempty) {x : W.Carrier} (hx : x ∈ F.innerDom)
    (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) (BordismB.ofOtherDiffeomorph W.bordism).symm
      (F.embedding h (F.map x))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.embedding h) (F.map x) v) : E₂) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2) (F.inverse h) (F.map x) v := by
  set J := BordismB.ofOtherDiffeomorph W.bordism
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.embedding h) (F.map x) :=
    (J.mdifferentiable (by simp) _).comp _
      ((F.contMDiffAt_inverse h hx).mdifferentiableAt (by simp))
  have e : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2) (J.symm ∘ F.embedding h) (F.map x) = _ :=
    mfderiv_comp (F.map x) (J.symm.mdifferentiable (by simp) _) h1
  rw [show J.symm ∘ F.embedding h = F.inverse h from
    funext fun q => J.symm_apply_apply _] at e
  exact (DFunLike.congr_fun e v).symm

include hI hO hK hlab in
/-- **The graph follows the drawn graph.** -/
theorem isFollowedBy_cobordismGraph :
    (F.cobordismGraph hI hO K hK).IsFollowedBy W.graph
      (BordismB.ofOtherDiffeomorph W.bordism).symm := by
  set G := F.cobordismGraph hI hO K hK
  set J := BordismB.ofOtherDiffeomorph W.bordism
  have hst : ∀ e, (F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) =
        F.isReading.strand e ∧
      (F.diagram hI hO K hK).framing (W.graph.ribbonEquiv e) = F.isReading.framing e := fun e =>
    ⟨congrArg F.isReading.strand (W.graph.ribbonEquiv.symm_apply_apply e),
      congrArg F.isReading.framing (W.graph.ribbonEquiv.symm_apply_apply e)⟩
  refine ⟨⟨fun e t ht => ?_, fun z hz => ?_⟩, fun c => ?_, fun w hw => ?_⟩
  · by_cases hint : (collarModel 2).IsInteriorPoint (W.graph.curve e t)
    swap
    · obtain ⟨i, b, k, he, hb, hk⟩ := exists_free_of_boundary ht hint
      exact Or.inl ⟨i, b, k, he, hb, hk⟩
    refine Or.inr ?_
    obtain ⟨s, hs, hcs, hdata⟩ := exists_Icc_parameter e ht
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hdata F.isReading
    set q := F.isReading.strand e s
    have hd := W.graph.Icc_subset_domain' e hs
    have hin : W.graph.curve e t ∈ F.innerDom :=
      ⟨F.isReading.image_subset (W.graph.curve_mem e ht), hint⟩
    have hq : q = F.map (W.graph.curve e t) := e₁.symm.trans (F.isReading.strand_eq e ht)
    have h : F.spaceNhd.Nonempty := ⟨_, mem_image_of_mem F.map hin⟩
    have hchart : F.embedding h q = J (W.graph.curve e t) := by
      rw [hq]
      exact F.embedding_map h (W.graph.curve_mem e ht) hint
    have hcube : q ∈ openCube := by
      rw [hq]
      exact F.mem_openCube _ (W.graph.curve_mem e ht) hint
    refine ⟨⟨F.embedding h q,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.embedding h) q
          (((1 : ℝ) * outward true) • deriv (F.isReading.strand e) s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.embedding h) q
          ((1 : ℝ) • F.isReading.framing e s + (0 : ℝ) • deriv (F.isReading.strand e) s),
        K.ribbon (W.graph.ribbonEquiv e)⟩, ?_,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.embedding h) q (F.isReading.vectors e s), 1,
      one_pos, ?_, strandColour_eq K e hK, ?_, ?_, ?_⟩
    · rw [CobordismGraph.mem_figure_fst_iff]
      refine ⟨h, (q, ((1 : ℝ) * outward true) • deriv (F.isReading.strand e) s,
        (1 : ℝ) • F.isReading.framing e s + (0 : ℝ) • deriv (F.isReading.strand e) s,
        K.ribbon (W.graph.ribbonEquiv e)),
        ⟨W.graph.ribbonEquiv e, s, hs, 1, one_pos, 1, one_pos, 0, ?_⟩, hcube, rfl⟩
      show _ = ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) s,
        ((1 : ℝ) * outward true) • deriv ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e)) s,
        (1 : ℝ) • (F.diagram hI hO K hK).framing (W.graph.ribbonEquiv e) s +
          (0 : ℝ) • deriv ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e)) s, _)
      rw [(hst e).1, (hst e).2]
      rfl
    · show _ = J.symm (F.embedding h q)
      rw [hchart, J.symm_apply_apply]
    · refine Eq.trans ?_ (one_smul ℝ _).symm
      show _ = mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J.symm (F.embedding h q) _
      rw [RibbonGraphB.outward, if_pos rfl, one_mul, one_smul, ← e₂, hq,
        F.mfderiv_symm_chart h hin]
      rw [← F.isReading.strand_eq e ht]
      exact (F.mfderiv_inverse_velocity h e ht hint).symm
    · show _ = mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J.symm (F.embedding h q) _
      rw [← e₃, hq, F.mfderiv_symm_chart h hin, ← F.isReading.strand_eq e ht]
      exact (F.mfderiv_inverse_band h e ht hint).symm
    · refine ⟨F.embedding h, q, ((1 : ℝ) * outward true) • deriv (F.isReading.strand e) s,
        F.isReading.vectors e s,
        (1 : ℝ) • F.isReading.framing e s + (0 : ℝ) • deriv (F.isReading.strand e) s, rfl, ?_,
        ?_, rfl, rfl, rfl, ?_⟩
      · exact ((G.contMDiffOn_chart h).contMDiffAt (G.isOpen_nhd.mem_nhds
          (hq ▸ mem_image_of_mem F.map hin))).mdifferentiableAt (by simp)
      · exact G.preservesAt_chart h q (hq ▸ mem_image_of_mem F.map hin)
      · rw [RibbonGraphB.outward, if_pos rfl, one_mul, one_smul, one_smul, zero_smul, add_zero]
        exact F.isReading.inCone_framing e hd
  · rw [CobordismGraph.mem_figure_fst_iff] at hz
    obtain ⟨h, _, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube, rfl⟩ := hz
    obtain ⟨e, rfl⟩ := W.graph.ribbonEquiv.surjective ρ
    have hd := W.graph.Icc_subset_domain' e hs
    have hcube' : F.map (W.graph.curve e s) ∈ openCube := by
      rw [← F.isReading.strand_eq e hd, ← (hst e).1]
      exact hcube
    refine ⟨e, s, hd, ?_⟩
    show _ = J.symm (F.embedding h ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) s))
    rw [(hst e).1, F.chart_strand h e hd
      (F.isInteriorPoint_of_mem_openCube (W.graph.curve_mem e hd) hcube'), J.symm_apply_apply]
  · have hint : ∀ {q : ℝ × ℝ}, q ∈ unitSquare →
        (collarModel 2).IsInteriorPoint (W.graph.coupon c q) := isInteriorPoint_coupon c
    have hmem : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    have h : F.spaceNhd.Nonempty := ⟨_, mem_image_of_mem F.map
      (show W.graph.coupon c (0, 0) ∈ F.innerDom from
        ⟨F.isReading.image_subset (W.graph.coupon_mem c hmem), hint hmem⟩)⟩
    refine ⟨(F.embedding h ∘ unitSquare.domRestrict (F.isReading.plaque c),
      Arrow.mk (K.coupon c)), ?_, ⟨id, ?_, fun q hq hq' => ?_⟩, ?_⟩
    · exact (CobordismGraph.mem_figure_snd_iff _ _).2 ⟨h, _, ⟨c, rfl⟩, rfl⟩
    · exact ⟨contDiff_id, bijOn_id _, fun _ _ => rfl, fun _ _ _ => rfl,
        fun q _ => by simp⟩
    · show _ = J.symm (F.embedding h (F.isReading.plaque c q))
      have hs : q ∈ unitSquare := hq'
      rw [F.isReading.plaque_eq c hs, F.embedding_map h (W.graph.coupon_mem c hs) (hint hs),
        J.symm_apply_apply]
    · exact ⟨_, _, W.graph.openGraph.baseColour_eq K.ribbon c false,
        W.graph.openGraph.baseColour_eq K.ribbon c true,
        (hlab c).symm⟩
  · obtain ⟨h, _, ⟨c, rfl⟩, rfl⟩ := (CobordismGraph.mem_figure_snd_iff _ _).1 hw
    refine ⟨c, ?_⟩
    have key : ∀ q ∈ unitSquare, J.symm (F.embedding h (F.isReading.plaque c q)) =
        W.graph.coupon c q := fun q hq => by
      rw [F.isReading.plaque_eq c hq, F.embedding_map h (W.graph.coupon_mem c hq)
        (isInteriorPoint_coupon c hq), J.symm_apply_apply]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [← RibbonSkein.OtherBridge.unitSquare_eq] at hq
      exact ⟨_, ⟨⟨q, hq⟩, rfl⟩, key q hq⟩
    · rintro ⟨_, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
      exact ⟨q, RibbonSkein.OtherBridge.unitSquare_eq ▸ hq, (key q hq).symm⟩

include hI hO hK hlab in
/-- **The cobordism reads the one of its reading in space.** -/
theorem isReading_cobordism :
    (F.cobordism hI hO K hK).IsReading W (BordismB.ofOtherDiffeomorph W.bordism).symm := by
  have hG := F.support_cobordismGraph hI hO K hK
  have hfollow := F.isFollowedBy_cobordismGraph hI hO K hK hlab
  set J := BordismB.ofOtherDiffeomorph W.bordism
  refine { toIsFollowedBy := hfollow, toIsPlainReading := ?_ }
  refine ⟨rfl, (BordismB.isOrientationPreserving_roundTrip W.bordism).symm_diffeomorph,
    fun x => ?_, fun y => ?_, ?_, fun hempty => ?_, fun i t ht => ?_, fun j hj hjp => ?_⟩
  · exact (BordismB.roundTrip W.bordism).symm_apply_apply (W.bordism.inFace x)
  · exact (BordismB.roundTrip W.bordism).symm_apply_apply (W.bordism.outFace y)
  · show _ = J.symm '' (F.cobordismGraph hI hO K hK).support
    rw [hG, image_image]
    simp only [J.symm_apply_apply, image_id']
  · by_contra hne
    obtain ⟨w, hw, -⟩ := hfollow.coupon ⟨0, Nat.pos_of_ne_zero hne⟩
    exact eq_empty_iff_forall_notMem.1 hempty w hw
  · rcases hfollow.strand (Sum.inr i) t (Ioo_subset_Icc_self ht) with
      ⟨i', b, k, -, hb, -⟩ | ⟨z, hz, w, a, -, h1, -, -, h4, h5⟩
    · subst hb
      fin_cases b <;> simp at ht
    refine ⟨z, hz, w, h1, h4, fun u hu => ?_⟩
    obtain ⟨φ, q, T₀, v₀, ν₀, e₁, e₂, e₃, e₄, e₅, e₆, -⟩ := id h5
    exact h5.linearIndependent_segment
      ⟨φ, q, T₀, ν₀, ν₀, e₁, e₂, e₃, e₄, e₆, e₆, inCone_self _ _⟩
      ((F.cobordismGraph hI hO K hK).linearIndependent_of_mem_figure hz) hu
  · exact omega_eq_neg_map W hG j hj hjp

end FaceReading

/-- **Every cobordism between images of surfaces is diffeomorphic to a reading.** -/
theorem exists_isReading (W : Canon.DecoratedCobordism S.toOther S'.toOther) :
    ∃ (W' : Canon.DecoratedCobordism S.toOther S'.toOther) (M : DecoratedCobordism S S')
      (J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ W'.Carrier),
      W.IsDiffeomorphic W' ∧ M.IsReading W' J := by
  obtain ⟨W', hW', hO, hI⟩ := Canon.DecoratedCobordism.exists_adaptedCollars W
  obtain ⟨F⟩ := exists_faceReading W' hI hO
  obtain ⟨K, hK, hlab⟩ := Bridge.exists_openColouring W'.graph
  exact ⟨W', F.cobordism hI hO K hK, _, hW', F.isReading_cobordism hI hO K hK hlab⟩

end CGP

end
