/-
A stated tangle with more states at a boundary component than crossings of a parallel line is
zero.
-/
import Canon.Lemmas.Skein.ModelChangeLift
import Canon.Lemmas.Skein.MullerShift.CollarZeroBigon
import Canon.Bridge.Proofs.MullerSkein.Shift.CollarZeroPush
import Canon.Lemmas.Skein.SplittingInjective
import Canon.Lemmas.Skein.SummandPair

/-!
# States at a boundary component and crossings of a parallel line

Let `κ` be a collar of a component of the boundary of a punctured bordered surface.  A stated
tangle which crosses the line `x = c` of the collar vertically transversely, for a small `c`,
at most `k` times, and whose state sum over the component exceeds `k`, has class zero: the
surface is glued from the slab `x ≤ c` and itself, the splitting homomorphism is injective, and
the part over the slab of every lift is zero in the bigon.  In particular this holds for a
tangle with more than `k` ends on the component, all of which have the state `+`.

## Main statements

* `Skein.StatedSkein.exists_pos_forall_mk_eq_zero_of_collar`: the vanishing.
-/

open scoped Manifold ContDiff TensorProduct
open Set Manifold

noncomputable section

universe v

namespace Skein

/-- **More states at a boundary component than crossings next to it.**  There is a `c₀` such
that the following holds for `c ≤ c₀`.  Let `κ` be a collar of a component of the boundary of a
punctured bordered surface and `T` a stated tangle which is vertically transverse to the line
`x = c` of the collar, whose points over this line are covered by `k` connected sets of them.
If the state sum of `T` over the component exceeds `k`, the class of `T` is zero. -/
theorem StatedSkein.exists_pos_forall_mk_eq_zero_of_collar :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c ∈ Ioc 0 c₀,
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S},
      Surface.IsPuncturedBordered o → ∀ {κ : Icc (0 : ℝ) 1 × ℝ → S},
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ κ → Function.Injective κ → IsClosedMap κ →
      IsOpen (κ '' {z | (z.1 : ℝ) < 1}) → Bigon.orientation.Preserves o κ →
      (∀ z, (z.1 : ℝ) < 1 → (κ z ∈ (𝓡∂ 2).boundary S ↔ (z.1 : ℝ) = 0)) →
      ∀ (R : Type v) [CommRing R] (r : Rˣ) (T : StatedSurfaceTangle (𝓡∂ 2) S),
        T.IsVerticallyTransverse (κ '' {z | (z.1 : ℝ) = c}) →
        ∀ {k : ℕ} (Y : Fin k → Set (S × ℝ)), (∀ i, IsPreconnected (Y i)) →
          (∀ i, Y i ⊆ {p | p ∈ T.1.1 ∧ p.1 ∈ κ '' {z | (z.1 : ℝ) = c}}) →
          (∀ p ∈ T.1.1, p.1 ∈ κ '' {z | (z.1 : ℝ) = c} → ∃ i, p ∈ Y i) →
          (k : ℤ) < T.stateSum (κ '' {z | (z.1 : ℝ) = 0}) →
          StatedSkein.mk o R r T = 0 := by
  obtain ⟨c₀, hc₀, hc₁, hglue⟩ := CollarZero.exists_pos_forall_isEdgeGluing
  refine ⟨c₀, hc₀, hc₁, fun c hc S _ _ _ _ o hS κ hκ hinj hclosed hopen hpres hbd R _ r T hT k Y
    hY hYsub hcov hlt => ?_⟩
  obtain ⟨P, hg⟩ := hglue c hc hS hκ hinj hclosed hopen hpres hbd
  have hgm : MapsTo (fun x : ℝ => c * x) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨mul_nonneg hc.1.le hx.1,
      (mul_le_mul (hc.2.trans hc₁.le) hx.2 hx.1 zero_le_one).trans (one_mul 1).le⟩
  obtain ⟨hGs, hGi, hGc, -⟩ := CollarZero.segMap_prod_spec (f := fun x : ℝ => c * x)
    (contDiff_const.mul contDiff_id) hgm fun x _ => by
      rw [show deriv (fun y : ℝ => c * y) x = c * 1 from ((hasDerivAt_id x).const_mul c).deriv]
      simpa using hc.1
  -- the slab as a map of the strip
  set G : Icc (0 : ℝ) 1 × ℝ → S :=
    κ ∘ Prod.map (CollarZero.segMap fun x => c * x) id with hGdef
  have hG : Topology.IsClosedEmbedding G := .of_continuous_injective_isClosedMap
    (hκ.comp hGs).continuous (hinj.comp hGi) (hclosed.comp hGc)
  have hG1 : ∀ z : Icc (0 : ℝ) 1 × ℝ, (G z ∈ κ '' {z | (z.1 : ℝ) = c} ↔ (z.1 : ℝ) = 1) ∧
      (G z ∈ κ '' {z | (z.1 : ℝ) = 0} ↔ (z.1 : ℝ) = 0) := by
    intro z
    have hz : ((Prod.map (CollarZero.segMap fun x => c * x) id z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
        c * z.1 := CollarZero.segMap_coe hgm z.1
    rw [hGdef, Function.comp_apply, hinj.mem_set_image, hinj.mem_set_image]
    simp only [Set.mem_ofPred_eq, hz]
    exact ⟨mul_eq_left₀ hc.1.ne', by simp [hc.1.ne']⟩
  let eB := HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ)
  have hslab : ∀ z, CollarZero.slab κ c (eB z) = G z := fun z => by
    rw [CollarZero.slab, Equiv.symm_apply_apply]
    rfl
  -- the wall
  have hW : Sum.elim (CollarZero.slab κ c) P '' (Sum.inl '' CollarZero.line 1) =
      κ '' {z | (z.1 : ℝ) = c} := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rw [Sum.elim_inl, hslab]
      exact (hG1 z).1.2 hz
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Sum.inl (eB (⟨1, zero_le_one, le_rfl⟩, w.2)),
        mem_image_of_mem _ (mem_image_of_mem _ rfl), ?_⟩
      rw [Sum.elim_inl, hslab, hGdef, Function.comp_apply]
      refine congrArg κ (Prod.ext (Subtype.ext ?_) rfl)
      exact (CollarZero.segMap_coe hgm _).trans ((mul_one c).trans hw.symm)
  obtain ⟨θ, hθ⟩ := (hg.existsUnique_isSplittingHom (R := R) (r := r)).exists
  refine IsSplittingHom.injective
    (Surface.isPuncturedBordered_sum CollarZero.isPuncturedBordered_bigon hS) hθ ?_
  rw [map_zero, hθ.2 T (by rw [hW]; exact hT)]
  -- every lift has class zero
  have : Nonempty S := ⟨κ (⟨0, le_rfl, zero_le_one⟩, 0)⟩
  set oB := HalfLineProdRealOverHalfSpace.orientation Bigon.orientation with hoB
  have hl : IsSummand oB (oB.sum o) Sum.inl _ := isSummand_inl oB o
  have hr : IsSummand o (oB.sum o) Sum.inr _ := isSummand_inr oB o
  obtain ⟨e, he⟩ := StatedSkein.exists_linearEquiv_tmul_boundaryPart hl hr
    isCompl_range_inl_range_inr R r
  refine (finsum_mem_congr rfl fun L hL => ?_).trans (finsum_mem_zero _)
  refine e.injective ?_
  rw [he, map_zero]
  suffices hA : StatedSkein.mk oB R r (L.boundaryPart hl) = 0 by rw [hA, TensorProduct.zero_tmul]
  -- the part over the slab, in the bigon
  set A := L.boundaryPart hl with hAdef
  have hb : ∀ x : ↥(Icc (0 : ℝ) 1) × ℝ, chartAt (ModelProd (EuclideanHalfSpace 1) ℝ) x x ∈
      halfLineProdReal.toOpenPartialHomeomorph.source :=
    chartAt_mem_source_halfLineProdReal _
  have he₁ := isMarkedEmbedding_modelChange_equiv (h := hb) (contMDiffOn_halfLineProdReal ∞ _)
    (contMDiffOn_halfLineProdReal_symm ∞ _) Bigon.orientation
  have he₁' := isMarkedEmbedding_modelChange_equiv_symm (h := hb)
    (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _) Bigon.orientation
  set A' := A.mapEmbedding he₁' with hA'def
  have hback : A'.mapEmbedding he₁ = A :=
    StatedTangle.mapEmbedding_mapEmbedding_symm (e := eB.symm) he₁' he₁ A
  have hmem : ∀ (z : Icc (0 : ℝ) 1 × ℝ) (h : ℝ),
      (z, h) ∈ A'.1.1 ↔ (G z, h) ∈ T.1.1 := by
    intro z h
    rw [hA'def, StatedTangle.mapEmbedding_fst, mem_image_prodMap_equiv_iff, Equiv.symm_symm,
      hAdef, StatedTangle.boundaryPart_fst, mem_preimage, hL.1 (), mem_preimage]
    simp only [Prod.map_apply, id_eq, Sum.elim_inl]
    rw [hslab]
  suffices hA' : StatedSkein.mk Bigon.orientation R r A' = 0 by
    obtain ⟨φ, hφ⟩ := StatedSkein.exists_linearMap_mapEmbedding R r he₁
    have h := hφ A'
    rw [hA', map_zero, hback] at h
    exact h.symm
  have hΨ : Topology.IsClosedEmbedding (Prod.map G (id : ℝ → ℝ)) := hG.prodMap .id
  refine Bigon.mk_eq_zero_of_lt_stateSum_left R r A'
    (fun i => Prod.map G (id : ℝ → ℝ) ⁻¹' Y i) (fun i => ?_) (fun i p hp => ?_)
    (fun p hp hp1 => ?_) ?_
  · refine hΨ.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset ?_]
    · exact hY i
    intro q hq
    obtain ⟨w, hw, hwq⟩ := (hYsub i hq).2
    refine ⟨((⟨1, zero_le_one, le_rfl⟩, w.2), q.2), Prod.ext ?_ rfl⟩
    rw [Prod.map_fst, ← hwq, hGdef, Function.comp_apply]
    refine congrArg κ (Prod.ext (Subtype.ext ?_) rfl)
    exact (CollarZero.segMap_coe hgm _).trans ((mul_one c).trans hw.symm)
  · obtain ⟨h1, h2⟩ := hYsub i hp
    exact ⟨(hmem p.1 p.2).2 h1, (hG1 p.1).1.1 h2⟩
  · exact hcov _ ((hmem p.1 p.2).1 hp) ((hG1 p.1).1.2 hp1)
  -- the state sums
  refine hlt.trans_le (le_of_eq ?_)
  obtain ⟨n, m, c', a', σ, hpar, hA'1⟩ :
      ∃ (n m : ℕ) (c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
        (a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ),
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a' ∧
        A'.1 = (bandSystemSet c' a', bandEnds a' σ) := by
    obtain ⟨n, m, c', a', σ, h, hB, he'⟩ := A'.2
    exact ⟨n, m, c', a', σ, h, Prod.ext hB he'⟩
  have hA2 := StatedTangle.mapEmbedding_eq_of_eq he₁ hA'1
  rw [hback] at hA2
  have hstep : A.stateSum (CollarZero.line 0) = A'.stateSum {z | (z.1 : ℝ) = 0} := by
    rw [A.stateSum_eq (he₁.isTangleParam hpar) (congrArg Prod.snd hA2),
      A'.stateSum_eq hpar (congrArg Prod.snd hA'1)]
    unfold paramStateSum
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [CollarZero.line, Function.comp_apply, Prod.map_fst]
    exact @if_congr _ _ _ (Classical.dec _) _ _ _ _ _ eB.injective.mem_set_image rfl rfl
  rw [← hstep]
  have hlineb : CollarZero.line 0 ⊆
      (𝓡∂ 2).boundary (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact he₁.mapsTo z ((mem_boundary_strip_iff z).2 (Or.inl hz))
  have hEb : κ '' {z | (z.1 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hbd z (by rw [show (z.1 : ℝ) = 0 from hz]; exact one_pos)).2 hz
  refine T.stateSum_eq_of_image_eq A hEb hlineb (j := id) (j₂ := CollarZero.slab κ c)
    (injOn_id _) ?_ ?_ ?_
  · rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ h
    rw [hslab, hslab] at h
    rw [hG.injective h]
  · rw [Prod.map_id, image_id]
    ext ⟨y, h⟩
    constructor
    · rintro ⟨hy, w, hw, rfl⟩
      have hGw : G (⟨0, le_rfl, zero_le_one⟩, w.2) = κ w := by
        rw [hGdef, Function.comp_apply]
        refine congrArg κ (Prod.ext (Subtype.ext ?_) rfl)
        exact (CollarZero.segMap_coe hgm _).trans ((mul_zero c).trans hw.symm)
      refine ⟨(eB (⟨0, le_rfl, zero_le_one⟩, w.2), h), ⟨?_, mem_image_of_mem _ rfl⟩,
        Prod.ext (by simpa [hslab] using hGw) rfl⟩
      rw [hAdef, StatedTangle.boundaryPart_fst, mem_preimage, hL.1 (), mem_preimage]
      simp only [Prod.map_apply, id_eq, Sum.elim_inl]
      rw [hslab, hGw]
      exact hy
    · rintro ⟨⟨b, h'⟩, ⟨hb', z, hz, hzb⟩, hq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
      dsimp only at hzb
      subst hzb
      rw [hAdef, StatedTangle.boundaryPart_fst, mem_preimage, hL.1 (), mem_preimage] at hb'
      simp only [Prod.map_apply, id_eq, Sum.elim_inl] at hb' ⊢
      exact ⟨hb', by rw [hslab]; exact (hG1 z).2.2 hz⟩
  · intro l p q hp _ hpq hpq2 hl'
    rw [id_eq] at hpq
    rw [hAdef, StatedTangle.boundaryPart_snd, mem_preimage]
    refine (hL.2.1 () l (Sum.inl q.1, q.2) ?_).2 ?_
    · show CollarZero.slab κ c q.1 ∈ _
      rw [← hpq]
      exact hEb hp
    · show (CollarZero.slab κ c q.1, q.2) ∈ _
      rw [← hpq, ← hpq2]
      exact hl'

end Skein

end
