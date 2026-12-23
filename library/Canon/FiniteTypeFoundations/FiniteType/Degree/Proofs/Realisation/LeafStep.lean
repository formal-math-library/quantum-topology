/-
One flat model pushed into a copy of the standard pair at the bottom, with the classes of its
leaves.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.PairEmbedding
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.UpperLagrangian
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.HandleClasses
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.LeafModel
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.CubeCut
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.Pairs
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups

/-!
# One step of the factorisation of flat models

The first of several flat models in a cobordism is pulled into a copy of the sum of a layer and
the cap of genus three at the bottom.  The part above it maps back into the cobordism: it holds
the other models, avoids the cores of the leaves of the first, keeps the top, and its bottom goes
to the old bottom and, on the three new handles, to the meridians and the parallels of the leaves,
up to homotopy off the cores.

## Main results

* `FiniteTypeFoundations.exists_leafStep`.
-/

open Set Topology TopManifold Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A point of height less than `9/20` near the circle of radius `2` about `1` in the chart of a
leaf is near the solid torus of the leaf. -/
theorem flatYChart_inl_mem_flatYTubeRegion (k : Fin 3) {p : ℝ × ℂ} (hh : |p.1| < 9 / 20)
    (hn : |‖p.2 - 1‖ - 2| < 3 / 25) : flatYChart (Sum.inl k) p ∈ flatYTubeRegion := by
  refine ⟨hh, k, Or.inr ?_⟩
  show |‖slotDir k * (26 / 5 - p.2) - 21 / 5 * slotDir k‖ - 2| < 3 / 25
  rwa [show slotDir k * (26 / 5 - p.2) - 21 / 5 * slotDir k = slotDir k * -(p.2 - 1) by ring,
    norm_mul, norm_neg, norm_slotDir, one_mul]

/-- The core, the parallel and the meridian of a leaf of the flat Y-clasper lie near its solid
tori. -/
theorem flatYChart_leafMaps_mem_flatYTubeRegion (k : Fin 3) (z : Circle) :
    flatYChart (Sum.inl k) (leafCoreMap z) ∈ flatYTubeRegion ∧
      flatYChart (Sum.inl k) (leafParallelMap z) ∈ flatYTubeRegion ∧
      flatYChart (Sum.inl k) (leafMeridianMap z) ∈ flatYTubeRegion := by
  refine ⟨flatYChart_inl_mem_flatYTubeRegion k (by simp [leafCoreMap]) ?_,
    flatYChart_inl_mem_flatYTubeRegion k (by simp [leafParallelMap]) ?_,
    flatYChart_inl_mem_flatYTubeRegion k ?_ ?_⟩
  · show |‖(leafRadius z : ℂ) * z - 1‖ - 2| < 3 / 25
    rw [norm_leafRadius_mul_sub_one]
    norm_num
  · show |‖((101 / 100 * leafRadius z : ℝ) : ℂ) * z - 1‖ - 2| < 3 / 25
    have e : ((101 / 100 * leafRadius z : ℝ) : ℂ) * z - 1 =
        ((leafRadius z : ℂ) * z - 1) + (((1 / 100) * leafRadius z : ℝ) : ℂ) * z := by
      push_cast
      ring
    have hb : ‖((((1 / 100) * leafRadius z : ℝ) : ℂ) * z)‖ ≤ 3 / 100 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(leafRadius_mem z).1])]
      linarith [(leafRadius_mem z).2]
    have h := abs_norm_sub_norm_le (((101 / 100 * leafRadius z : ℝ) : ℂ) * z - 1)
      ((leafRadius z : ℂ) * z - 1)
    rw [norm_leafRadius_mul_sub_one,
      show ((101 / 100 * leafRadius z : ℝ) : ℂ) * z - 1 - ((leafRadius z : ℂ) * z - 1) =
        (((1 / 100) * leafRadius z : ℝ) : ℂ) * z by rw [e]; ring] at h
    linarith
  · show |(z : ℂ).im / 50| < 9 / 20
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 50)]
    linarith [(Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)]
  · show |‖((-(1 + (z : ℂ).re / 50) : ℝ) : ℂ) - 1‖ - 2| < 3 / 25
    have hre := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (show -(1 + (z : ℂ).re / 50) - 1 ≤ 0 by linarith), abs_lt]
    constructor <;> linarith

/-- The left summand of `F_(f + 0)` is the whole surface, up to homotopy. -/
theorem homotopic_sumLeft_zero (f : ℕ) :
    (sumLeft f 0 : C(standardSurface f, standardSurface f)).Homotopic (ContinuousMap.id _) := by
  let m : ℝ → ℝ → ℝ := fun t x => (1 - t) * leftCoord f 0 x + t * x
  have hmem : ∀ (t : unitInterval) (q : standardSurface f),
      (!₂[m t ((q : Space) 0), (q : Space) 1, (q : Space) 2] : Space) ∈ standardSurface f := by
    rintro ⟨t, ht0, ht1⟩ ⟨q, hx, hy, hz, hq⟩
    have hl := abs_le.1 (abs_leftCoord_le (g := f) (h := 0) hx)
    refine ⟨abs_le.2 ⟨?_, ?_⟩, hy, hz, ?_⟩
    · show -1 ≤ (1 - t) * leftCoord f 0 (q 0) + t * q 0
      nlinarith [(abs_le.1 hx).1]
    · show (1 - t) * leftCoord f 0 (q 0) + t * q 0 ≤ 1
      nlinarith [(abs_le.1 hx).2]
    set X := ((f : ℝ) + 1) / 2 * (q 0 + 1) with hX
    have hL : ((f : ℝ) + 1) / 2 * (leftCoord f 0 (q 0) + 1) = leftStretch f X := by
      rw [leftCoord, ← hX]
      push_cast
      field_simp
      ring
    have hcoord : ∀ i : Fin f, handleCoord f i !₂[m t (q 0), q 1, q 2] =
        (1 - t) * leftStretch f X + t * X - ((i : ℕ) + 1) := fun i => by
      simp only [handleCoord, Matrix.cons_val_zero, m]
      rw [← hL, hX]
      ring
    rcases le_or_gt X (f + 11 / 24) with hle | hlt
    · have e : (!₂[m t (q 0), q 1, q 2] : Space) = q := by
        have h0 : leftCoord f 0 (q 0) = q 0 := by
          have := hL.trans (leftStretch_of_le hle)
          field_simp at this
          nlinarith
        refine PiLp.ext fun l => ?_
        fin_cases l <;> simp [m, h0]
        ring
      show (q 2 = 0 ∧ _) ∨ ∃ i, _
      rw [e]
      exact hq
    · have hz0 : q 2 = 0 := by
        rcases hq with ⟨h, -⟩ | ⟨i, hi⟩
        · exact h
        · have h := (abs_le.1 (abs_handleCoord_le hi.le)).2
          have : ((i : ℕ) : ℝ) + 1 ≤ f := by exact_mod_cast i.isLt
          unfold handleCoord at h
          linarith
      refine Or.inl ⟨hz0, fun i => ?_⟩
      have hi : ((i : ℕ) : ℝ) + 1 ≤ f := by exact_mod_cast i.isLt
      have hlow : (f : ℝ) + 11 / 24 ≤ leftStretch f X := le_min hlt.le (by linarith)
      have hd : 11 / 24 ≤ handleCoord f i !₂[m t (q 0), q 1, q 2] := by
        rw [hcoord]
        nlinarith
      rw [coreDistSq, show (!₂[m t (q 0), q 1, q 2] : Space) 2 = 0 from hz0,
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
      nlinarith [sq_nonneg ((!₂[m t (q 0), q 1, q 2] : Space) 1)]
  refine ⟨⟨⟨fun tq => ⟨_, hmem tq.1 tq.2⟩, ?_⟩, fun q => Subtype.ext (PiLp.ext fun l => ?_),
    fun q => Subtype.ext (PiLp.ext fun l => ?_)⟩⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)) _
    fin_cases l <;> simp only [m] <;> fun_prop
  · fin_cases l <;> simp [sumLeft, leftPoint, m]
  · fin_cases l <;> simp [m]

namespace Cobordism

variable {g f : ℕ} {M X : Cobordism g f}

/-- A cobordism stacked on a product layer collapses onto it, only boundary points of the upper
factor having more than one preimage. -/
theorem exists_retraction_of_identity_right {i : C(M.carrier, X.carrier)}
    {j : C((Cobordism.identity f).carrier, X.carrier)}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = (Cobordism.identity f).top x) :
    ∃ r : C(X.carrier, M.carrier), (∀ a, r (i a) = a) ∧ (∀ u, r (j u) = M.bottom u.1) ∧
      ∀ x, r x ∉ range M.param → x = i (r x) := by
  classical
  have := M.compactSpace
  have := (Cobordism.identity f).compactSpace
  have := X.isTopologicalManifold.t2Space
  let r : X.carrier → M.carrier := fun x =>
    if h : x ∈ range i then h.choose
    else M.bottom (Classical.choose
      (show x ∈ range j from (hcov.symm.subset (mem_univ x)).resolve_left h)).1
  have hri : ∀ a, r (i a) = a := fun a => by
    have h : i a ∈ range i := ⟨a, rfl⟩
    simp only [r, dif_pos h]
    exact hi.injective h.choose_spec
  have hrj : ∀ u, r (j u) = M.bottom u.1 := fun u => by
    by_cases h : j u ∈ range i
    · obtain ⟨a, ha⟩ := h
      obtain ⟨x, rfl, rfl⟩ := (hm a u).1 ha
      rw [← ha, hri]
      exact congrArg M.bottom (congrArg Prod.fst (productParam_top x)).symm
    · simp only [r, dif_neg h]
      exact congrArg (fun v => M.bottom v.1) (hj.injective
        (Classical.choose_spec (show j u ∈ range j from ⟨u, rfl⟩)))
  have hq : IsQuotientMap (Sum.elim i j) := by
    refine (Continuous.isClosedMap (by fun_prop)).isQuotientMap (by fun_prop) fun x => ?_
    rcases hcov.symm.subset (mem_univ x) with ⟨a, ha⟩ | ⟨b, hb⟩
    exacts [⟨Sum.inl a, ha⟩, ⟨Sum.inr b, hb⟩]
  have hr : Continuous r := hq.continuous_iff.2 (by
    rw [show r ∘ Sum.elim i j = Sum.elim id fun u => M.bottom u.1 from
      funext (Sum.rec hri hrj)]
    exact continuous_id.sumElim (M.bottom.continuous.comp continuous_fst))
  refine ⟨⟨r, hr⟩, hri, hrj, fun x hx => ?_⟩
  rcases hcov.symm.subset (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact congrArg i (hri a).symm
  · exact absurd ⟨_, (hrj b).symm⟩ hx

end Cobordism

variable {g f k : ℕ}

/-- **One step of the factorisation.**  Surgeries along the models `J` are composites of
surgeries along `J'` on the part `M'` above with the standard pair beside a layer, and `ι` maps
this part back: the other models keep their places near the solid tori, the cores of the first
are avoided, the top is kept, and off all the cores the old handles of the bottom go to those of
`M` and the new ones to the meridians and to the parallels run backwards. -/
theorem exists_leafStep (M : Cobordism g f) (P : M.InteriorPiece)
    {J : Fin (k + 1) → ℝ × ℂ → P.space.carrier} (hJ : IsLeafModel P J) :
    ∃ (M' : Cobordism g (f + 3)) (P' : M'.InteriorPiece)
      (J' : Fin k → ℝ × ℂ → P'.space.carrier) (ι : C(M'.carrier, M.carrier)),
      IsLeafModel P' J' ∧ (M.IsLagrangian → M'.IsLagrangian) ∧
      (∀ v, ∀ y ∈ flatYDomain, y ∈ flatYTubeRegion →
        ι (P'.map (J' v y)) = P.map (J v.succ y)) ∧
      (∀ v, ∀ y ∈ flatYDomain, y ∈ flatYTubeRegion →
        ∀ z, ι z = P.map (J v.succ y) → z = P'.map (J' v y)) ∧
      (∀ (i : Fin 3) (z : M'.carrier), ι z ∉ leafCore P J (0, i)) ∧
      (∀ (p : Finset (Fin (k + 1))) (S : Cobordism g f),
        M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) S →
        ∀ S' : Cobordism g (f + 3),
          M'.IsSurgeryAlong P'
            (fun x : (Finset.univ.filter fun v => v.succ ∈ p : Finset (Fin k)) × (Bool × Fin 3) =>
              J' x.1.1 ∘ flatYTube x.2) S' →
          (Quot.mk _ S : CobordismClass g f) = CobordismClass.comp (Quot.mk _ S')
            ((idClass f).tensor (if 0 ∈ p then pairY else pairE)).1) ∧
      (∀ x, ι (M'.top x) = M.top x) ∧
      ∀ b' : C(standardSurface (f + 3), {y : M.carrier // ∀ s, y ∉ leafCore P J s}),
        (∀ x, (b' x).1 = ι (M'.bottom x)) →
        (∀ b : C(standardSurface f, {y : M.carrier // ∀ s, y ∉ leafCore P J s}),
          (∀ x, (b x).1 = M.bottom x) →
          ∀ c, firstHomologyMap b' (firstHomologyMap (sumLeft f 3) c) = firstHomologyMap b c) ∧
        ∀ (i : Fin 3) (γm γp : C(Circle, {y : M.carrier // ∀ s, y ∉ leafCore P J s})),
          (∀ z, (γm z).1 = leafPoint P J (0, i) (leafMeridianMap z)) →
          (∀ z, (γp z).1 = leafPoint P J (0, i) (leafParallelMap z)) →
          firstHomologyMap b' (firstHomologyMap (sumRight f 3) (loopClassInt (alphaLoop (i + 1)))) =
              circleClass γm ∧
            firstHomologyMap b' (firstHomologyMap (sumRight f 3) (loopClassInt (betaLoop (i + 1))))
              = -circleClass γp := by
  classical
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := M.compactSpace
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space P.space.carrier := P.isOrientedPiece.1.isEmbedding.t2Space
  -- the placed handlebodies
  choose E J₁ hE hEU hEc hJ₁i hJ₁s hJ₁o hJ₁J hJ₁E hEJ using fun v =>
    P.exists_engulfing_of_model (hJ.injOn v) (hJ.contMDiffOn v) (hJ.preservesAt v)
  have hEd : Pairwise fun a b => Disjoint (E a '' modelOpen) (E b '' modelOpen) := fun a b hab =>
    ((disjoint_image_iff P.isOrientedPiece.1.injective).2 (hJ.disjoint hab)).mono (hEU a) (hEU b)
  have hEi : ∀ a, E a '' modelOpen ⊆ manifoldInterior 3 M.carrier := fun a x hx => by
    obtain ⟨y, -, rfl⟩ := hEU a hx
    exact P.map_mem_interior y
  have hJ₁d : Pairwise fun a b => Disjoint (J₁ a '' flatYDomain) (J₁ b '' flatYDomain) :=
    fun a b hab => (disjoint_image_iff P.isOrientedPiece.1.injective).1
      ((hEd hab).mono ((hJ₁E a).trans (image_mono modelCore_subset_modelOpen))
        ((hJ₁E b).trans (image_mono modelCore_subset_modelOpen)))
  -- the points kept in place
  set C : Set (ℝ × ℂ) :=
    toSpace.symm '' (Subtype.val ''
      ⋃ c, standardTube c '' ((univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1)) ∪
    ⋃ i : Fin 3, ((range fun z => flatYChart (Sum.inl i) (leafCoreMap z)) ∪
      (range fun z => flatYChart (Sum.inl i) (leafParallelMap z))) ∪
      range fun z => flatYChart (Sum.inl i) (leafMeridianMap z) with hC
  have hCtube : ∀ c, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1, flatYTube c q ∈ C :=
    fun c q hq => Or.inl ⟨_, ⟨_, mem_iUnion.2 ⟨c, q, hq, rfl⟩, rfl⟩,
      (congrArg toSpace.symm (Cobordism.coe_standardTube c q)).trans
        (toSpace.symm_apply_apply _)⟩
  have hCleaf : ∀ (i : Fin 3) (z : Circle), flatYChart (Sum.inl i) (leafCoreMap z) ∈ C ∧
      flatYChart (Sum.inl i) (leafParallelMap z) ∈ C ∧
      flatYChart (Sum.inl i) (leafMeridianMap z) ∈ C := fun i z =>
    ⟨Or.inr (mem_iUnion.2 ⟨i, Or.inl (Or.inl ⟨z, rfl⟩)⟩),
      Or.inr (mem_iUnion.2 ⟨i, Or.inl (Or.inr ⟨z, rfl⟩)⟩),
      Or.inr (mem_iUnion.2 ⟨i, Or.inr ⟨z, rfl⟩⟩)⟩
  have hCc : IsCompact C := by
    refine ((Cobordism.isCompact_iUnion_standardTube.image continuous_subtype_val).image
      toSpace.symm.continuous).union (isCompact_iUnion fun i => ?_)
    have hc : Continuous (flatYChart (Sum.inl i)) := by
      show Continuous fun p => slotRot i (stdFlip false p)
      simp only [slotRot, stdFlip, Bool.false_eq_true, if_false]
      fun_prop
    exact ((isCompact_range (hc.comp leafCoreMap.continuous)).union
      (isCompact_range (hc.comp leafParallelMap.continuous))).union
        (isCompact_range (hc.comp leafMeridianMap.continuous))
  have hCsub : ∀ y ∈ C, y ∈ flatYDomain ∧ y ∈ flatYTubeRegion := by
    rintro y (⟨_, ⟨_, hw, rfl⟩, rfl⟩ | hy)
    · obtain ⟨c, q, -, rfl⟩ := mem_iUnion.1 hw
      rw [Cobordism.coe_standardTube, toSpace.symm_apply_apply]
      exact ⟨flatYTube_mem_flatYDomain c q, flatYTube_mem_flatYTubeRegion c q⟩
    · obtain ⟨i, (⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩⟩ := mem_iUnion.1 hy
      exacts [⟨flatYChart_inl_mem_flatYDomain i (leafCoreMap_mem_leafDomain z),
          (flatYChart_leafMaps_mem_flatYTubeRegion i z).1⟩,
        ⟨flatYChart_inl_mem_flatYDomain i (leafParallelMap_mem_leafDomain z),
          (flatYChart_leafMaps_mem_flatYTubeRegion i z).2.1⟩,
        ⟨flatYChart_inl_mem_flatYDomain i (leafMeridianMap_mem_leafDomain z),
          (flatYChart_leafMaps_mem_flatYTubeRegion i z).2.2⟩]
  have hCR : ∀ y ∈ C, toSpace y ∈ handlebodyRegion := fun y hy => by
    obtain ⟨S, -, -, -, hSm, hSf⟩ := exists_handlebodySqueeze
    refine toSpace_mem_handlebodyRegion ?_
    have h := hSm (flatYDomain_subset_flatYPunctured (hCsub y hy).1)
    rwa [hSf (hCsub y hy).2, id_eq] at h
  set W : Set handlebodyRegion := Subtype.val ⁻¹' (toSpace '' C) with hW
  have hWc : IsCompact W := IsInducing.subtypeVal.isCompact_preimage' (hCc.image toSpace.continuous)
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨_, hCR y hy⟩, rfl⟩)
  have hce := isOpenEmbedding_capEmbedding.continuous
  have hpre : ∀ w, (capHomeomorph (capEmbedding w) : Space) = regionPreimage w := fun w =>
    congrArg Subtype.val (capHomeomorph.apply_symm_apply _)
  set K₀ : Set Space := (fun w => (capHomeomorph (capEmbedding w) : Space)) '' W
  have hK₀ : IsCompact K₀ := hWc.image
    (continuous_subtype_val.comp (capHomeomorph.continuous.comp hce))
  have hK₀i : K₀ ⊆ interior (standardHandlebody 3) := by
    rintro _ ⟨w, -, rfl⟩
    show (capHomeomorph (capEmbedding w) : Space) ∈ _
    rw [hpre]
    exact (regionPreimage w).2
  -- the stacked cobordism and the copy of the pair
  obtain ⟨X, hX⟩ := Cobordism.exists_isComposite M (Cobordism.identity f)
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hdn⟩ := id hX
  obtain ⟨r, hri, hrj, hr⟩ := Cobordism.exists_retraction_of_identity_right hi hj hcov hm
  obtain ⟨N, hN⟩ := Cobordism.exists_isTensor (Cobordism.identity f) capCobordism
  obtain ⟨iN, jN, hiN, hjN, hcovN, hmN, ht₁, ht₂, hb₁, hb₂, hs₁, hs₂⟩ := id hN
  obtain ⟨L, hL, hLb, hLs, hLi, hLK, hLo⟩ := Cobordism.exists_modelEmbedding M (0 : Fin (k + 1))
    hE hEc hEi hEd hi hj hcov hm ht hbo hu hdn hiN hjN hcovN hmN hb₁ hb₂ hs₁ hs₂ hK₀ hK₀i
  obtain ⟨hiO, hio⟩ := Cobordism.preservesOn_upper hi hcov hm ht
  have hjNi := (isOpenEmbedding_interior_of_injective N.isTopologicalManifold
    (X := handlebodyRegion) (fun d => by
      have : Nonempty handlebodyRegion := ⟨d⟩
      exact ⟨handlebodyRegion.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _,
        trivial⟩)
    (jN.continuous.comp hce) (hjN.injective.comp isOpenEmbedding_capEmbedding.injective)).2
  set K : Set N.carrier := (jN ∘ capEmbedding) '' W with hKdef
  have hKi : K ⊆ manifoldInterior 3 N.carrier := by
    rintro _ ⟨w, -, rfl⟩
    exact hjNi w
  -- the value on the points kept
  have hL0 : ∀ (w : handlebodyRegion) (y : ℝ × ℂ), y ∈ C → (w : Space) = toSpace y →
      jN (capEmbedding w) ∈ K ∧ L (jN (capEmbedding w)) = i (P.map (J 0 y)) := by
    intro w y hy hwy
    have hw : w ∈ W := ⟨y, hy, hwy.symm⟩
    refine ⟨⟨w, hw, rfl⟩, (hLK _ ⟨w, hw, rfl⟩).trans (congrArg i ?_)⟩
    rw [hpre, capPlace_regionPreimage, hwy]
    exact hEJ 0 y (hCsub y hy).2
  -- the family with the first model last
  set ρ : Fin (k + 1) ≃ Fin (k + 1) := finRotate (k + 1) with hρ
  have hρs : ∀ v : Fin k, ρ v.castSucc = v.succ := fun v => by simp [ρ, Fin.coeSucc_eq_succ]
  have hρl : ρ (Fin.last k) = 0 := by simp [ρ]
  let U : Fin (k + 1) → Set P.space.carrier := fun a => J₁ (ρ a) '' flatYDomain
  let κ : Fin (k + 1) × (Bool × Fin 3) → ℝ × ℂ → P.space.carrier :=
    fun x => J (ρ x.1) ∘ flatYTube x.2
  have htube : ∀ a c, J a ∘ flatYTube c = J₁ a ∘ flatYTube c := fun a c =>
    funext fun q => (hJ₁J a (flatYTube_mem_flatYTubeRegion c q)).symm
  have hY : ∀ a, IsYGraphTubes P.space.orientation (U a) fun c => κ (a, c) := fun a => by
    obtain ⟨G, σ, hG, hκ⟩ := exists_isYGraph_isSurgeryTube (hJ₁i (ρ a)) (hJ₁s _) (hJ₁o _)
    refine ⟨G, σ, hG, ?_⟩
    rw [show (fun x => κ (a, σ x)) = fun x => J₁ (ρ a) ∘ flatYTube (σ x) from
      funext fun x => htube _ _]
    exact hκ
  have hd : Pairwise fun a b => Disjoint (U a) (U b) := fun a b hab =>
    hJ₁d fun e => hab (ρ.injective e)
  have hoff : ∀ a : Fin k, Disjoint ((P.comp hiO hio).map '' U a.castSucc) (range L) := fun a => by
    refine (hLo _ (show ρ a.castSucc ≠ 0 from hρs a ▸ Fin.succ_ne_zero a)).mono_left ?_
    show (i ∘ P.map) '' U a.castSucc ⊆ _
    rw [image_comp]
    exact image_mono (hJ₁E _)
  obtain ⟨N₁, hN₁⟩ := Cobordism.exists_isTensor (Cobordism.identity f) pairCobordism
  have hτ := (Cobordism.isSurgeryRelBoundary_tensor hiN hjN hcovN hmN ht₁ ht₂ hb₁ hb₂ hs₁ hs₂ hN₁
    (isSurgeryRelBoundary_self_of_isEmpty
      (Empty.elim : Empty → ℝ × ℂ → (Cobordism.identity f).carrier) _)
    isSurgeryAlong_pairCobordism (fun x => x.elim)
    fun c t _ => capPiece.map_notMem_range _).reindex (Equiv.emptySum Empty _).symm
  obtain ⟨M', O, φ, hφ, i', hi', hi'φ, hUO, hi'K, hi't, ⟨H, hH, hH', hHK⟩, hcut⟩ :=
    exists_upperCut (P.comp hiO hio) (U := U) (κ := κ) hY hd N N₁ hτ L hL hLb hLs hLi
      (hWc.image (jN.continuous.comp hce)) hKi
      (fun c q hq => by
        obtain ⟨h1, h2⟩ := hL0 (standardTube c q) _ (hCtube c q hq)
          (Cobordism.coe_standardTube c q)
        refine ⟨h1, h2.trans ?_⟩
        show i (P.map (J 0 (flatYTube c q))) = i (P.map (J (ρ (Fin.last k)) (flatYTube c q)))
        rw [hρl])
      hoff
  change TopologicalSpace.Opens P.space.carrier at O
  let P' : M'.InteriorPiece := ⟨⟨O, P.space.orientation.restrictOpens O⟩, φ, hφ⟩
  have hmemO : ∀ v : Fin k, ∀ y ∈ flatYDomain, J₁ v.succ y ∈ O := fun v y hy =>
    hUO v (hρs v ▸ ⟨y, hy, rfl⟩ : J₁ v.succ y ∈ U v.castSucc)
  let J' : Fin k → ℝ × ℂ → O := fun v =>
    have : Nonempty O := ⟨⟨_, hmemO v _ (flatYTube_mem_flatYDomain (false, 0) (0, 0))⟩⟩
    opensLift O (J₁ v.succ)
  have hJ' : ∀ v, ∀ y ∈ flatYDomain, (J' v y : P.space.carrier) = J₁ v.succ y := fun v y hy =>
    have : Nonempty O := ⟨⟨_, hmemO v y hy⟩⟩
    coe_opensLift (g := J₁ v.succ) (hmemO v y hy)
  let ι : C(M'.carrier, M.carrier) := r.comp i'
  have hback : ∀ (w : P.space.carrier) z, ι z = P.map w → i' z = i (P.map w) := fun w z h => by
    have h' := hr (i' z) fun hb => P.map_notMem_range w (by
      rw [← show r (i' z) = P.map w from h]
      exact hb)
    exact h'.trans (congrArg i h)
  -- surgeries
  have hsurg : ∀ (p : Finset (Fin (k + 1))) (S : Cobordism g f),
      M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) S →
      ∀ S' : Cobordism g (f + 3),
        M'.IsSurgeryAlong P'
          (fun x : (Finset.univ.filter fun v => v.succ ∈ p : Finset (Fin k)) × (Bool × Fin 3) =>
            J' x.1.1 ∘ flatYTube x.2) S' →
        (Quot.mk _ S : CobordismClass g f) = CobordismClass.comp (Quot.mk _ S')
          ((idClass f).tensor (if 0 ∈ p then pairY else pairE)).1 := by
    intro p S hS S' hS'
    obtain ⟨p, rfl⟩ : ∃ q : Finset (Fin (k + 1)), q.map ρ.toEmbedding = p :=
      ⟨p.map ρ.symm.toEmbedding, by simp [Finset.map_map]⟩
    have hfil : (Finset.univ.filter fun v : Fin k => v.succ ∈ p.map ρ.toEmbedding) =
        Finset.univ.filter fun v : Fin k => v.castSucc ∈ p := by
      refine Finset.filter_congr fun v _ => ?_
      rw [← hρs v, ← Equiv.coe_toEmbedding, Finset.mem_map']
    have hlast : (0 : Fin (k + 1)) ∈ p.map ρ.toEmbedding ↔ Fin.last k ∈ p := by
      rw [← hρl, ← Equiv.coe_toEmbedding, Finset.mem_map']
    rw [hfil] at hS'
    let e : p × (Bool × Fin 3) ≃ ↥(p.map ρ.toEmbedding) × (Bool × Fin 3) :=
      (ρ.subtypeEquiv fun a => (Finset.mem_map' _).symm).prodCongr (Equiv.refl _)
    obtain ⟨X', hX'⟩ := Cobordism.exists_isComposite S (Cobordism.identity f)
    have hSX : X.IsSurgeryAlong (P.comp hiO hio) (fun x : p × (Bool × Fin 3) => κ (x.1, x.2)) X' :=
      (Cobordism.isSurgeryRelBoundary_composite hi hj hcov hm ht hbo hu hdn hX'
        (IsSurgeryRelBoundary.reindex e hS)
        (isSurgeryRelBoundary_self_of_isEmpty
          (Empty.elim : Empty → ℝ × ℂ → (Cobordism.identity f).carrier) _)
        (fun x t _ => P.map_notMem_range _) fun y => y.elim).reindex (Equiv.sumEmpty _ Empty).symm
    have hcls : (Quot.mk _ X' : CobordismClass g f) = Quot.mk _ S :=
      (CobordismClass.comp_mk hX').symm.trans (CobordismClass.comp_identity _)
    rw [← hcls, hcut (fun x => J' x.1 ∘ flatYTube x.2) (fun a c t _ => ?_) p X' hSX S' hS']
    · refine congrArg _ ?_
      by_cases hl : Fin.last k ∈ p
      · exact (if_pos hl).trans ((CobordismClass.tensor_mk hN₁).symm.trans
          (congrArg (fun c => ((idClass f).tensor c).1)
            (if_pos (t := pairY) (e := pairE) (hlast.2 hl)).symm))
      · exact (if_neg hl).trans ((CobordismClass.tensor_mk hN).symm.trans
          (congrArg (fun c => ((idClass f).tensor c).1)
            (if_neg (t := pairY) (e := pairE) (hlast.not.2 hl)).symm))
    · show (J' a (flatYTube c t) : P.space.carrier) = J (ρ a.castSucc) (flatYTube c t)
      rw [hJ' a _ (flatYTube_mem_flatYDomain c t), hρs]
      exact hJ₁J _ (flatYTube_mem_flatYTubeRegion c t)
  -- the points off all cores
  have hcore : ∀ (s : Fin (k + 1) × Fin 3) (n : N.carrier), r (L n) ∈ leafCore P J s →
      ∃ (z : Circle) (w : handlebodyRegion), s.1 = 0 ∧
        (w : Space) = toSpace (flatYChart (Sum.inl s.2) (leafCoreMap z)) ∧
        n = jN (capEmbedding w) ∧ n ∈ K := by
    rintro ⟨v, a⟩ n ⟨z, hz⟩
    set y := flatYChart (Sum.inl a) (leafCoreMap z) with hy
    have hyC := (hCleaf a z).1
    have hLn : L n = i (P.map (J v y)) := by
      have h' := hr (L n) fun hb => P.map_notMem_range (J v y) (by rwa [← hz] at hb)
      rwa [← hz] at h'
    by_cases hv : v = 0
    · subst hv
      obtain ⟨hK', hK''⟩ := hL0 ⟨_, hCR y hyC⟩ y hyC rfl
      obtain rfl := hL.injective (hLn.trans hK''.symm)
      exact ⟨z, _, rfl, rfl, rfl, hK'⟩
    · exfalso
      refine disjoint_left.1 (hLo v hv) ⟨_, hJ₁E v ⟨_, ⟨y, (hCsub y hyC).1, rfl⟩, rfl⟩, ?_⟩
        ⟨n, hLn⟩
      rw [hJ₁J v (hCsub y hyC).2]
  let G : C({n : N.carrier // ∀ s, r (L n) ∉ leafCore P J s},
      {y : M.carrier // ∀ s, y ∉ leafCore P J s}) :=
    ⟨fun n => ⟨r (L n), n.2⟩, by fun_prop⟩
  have hGK : ∀ n, n ∉ K → ∀ s, r (L n) ∉ leafCore P J s := fun n hn s h => by
    obtain ⟨_, _, -, -, -, hn'⟩ := hcore s n h
    exact hn hn'
  refine ⟨M', P', J', ι,
    ⟨fun v a ha b hb e => ?_, fun v => ?_, fun v y hy => ?_, fun v w hvw => ?_⟩,
    fun hML => ?_, fun v y hy hy' => ?_, fun v y hy hy' z hz => ?_, fun a z hz => ?_, hsurg,
    fun x => ?_, fun b' hb' => ?_⟩
  · exact hJ₁i v.succ ha hb ((hJ' v a ha).symm.trans ((congrArg Subtype.val e).trans (hJ' v b hb)))
  · have : Nonempty O := ⟨⟨_, hmemO v _ (flatYTube_mem_flatYDomain (false, 0) (0, 0))⟩⟩
    exact contMDiffOn_opensLift (hJ₁s v.succ) (hmemO v)
  · have : Nonempty O := ⟨⟨_, hmemO v y hy⟩⟩
    exact preservesAt_opensLift isOpen_flatYDomain hy (hJ₁s v.succ) (hmemO v) (hJ₁o v.succ y hy)
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    exact disjoint_left.1 (hJ₁d fun h => hvw (Fin.succ_injective _ h)) ⟨a, ha, rfl⟩
      ⟨b, hb, (hJ' w b hb).symm.trans ((congrArg Subtype.val e).trans (hJ' v a ha))⟩
  · have hMe := hsurg ∅ M (isSurgeryRelBoundary_self_of_isEmpty _ _) M' (by
      have : IsEmpty ↥(Finset.univ.filter fun v : Fin k =>
          v.succ ∈ (∅ : Finset (Fin (k + 1)))) := ⟨fun x => by simpa using x.2⟩
      exact isSurgeryRelBoundary_self_of_isEmpty _ _)
    obtain ⟨Z, hZ⟩ := Cobordism.exists_isComposite M' N
    refine Cobordism.IsLagrangian.upper_of_isComposite hZ ?_
      (Cobordism.comap_top_idTensor isLagrangian_capCobordism hN)
    refine hML.of_equivalent (Cobordism.equivalent_of_mk_eq (hMe.trans ?_))
    rw [if_neg (Finset.notMem_empty _)]
    exact (congrArg _ (CobordismClass.tensor_mk hN)).trans (CobordismClass.comp_mk hZ)
  · refine (congrArg r (hi'φ (J' v y))).trans ?_
    show r (i (P.map (J' v y : P.space.carrier))) = _
    rw [hri, hJ' v y hy, hJ₁J _ hy']
  · refine hi'.injective ((hback _ z hz).trans (Eq.trans ?_ (hi'φ (J' v y)).symm))
    show _ = i (P.map (J' v y : P.space.carrier))
    rw [hJ' v y hy, hJ₁J _ hy']
  · obtain ⟨u, hu'⟩ := hz
    obtain ⟨hK', hK''⟩ := hL0 ⟨_, hCR _ (hCleaf a u).1⟩ _ (hCleaf a u).1 rfl
    exact hi'K _ hK' ⟨z, (hback _ z hu'.symm).trans hK''.symm⟩
  · show r (i' (M'.top x)) = _
    rw [hi't, ht, hri]
  -- the bottom
  have hN' : ∀ x, ∀ s, r (L (N.top x)) ∉ leafCore P J s := fun x =>
    hGK _ fun h => hKi h (N.param_mem_boundary _)
  let T : C(standardSurface (f + 3), {n : N.carrier // ∀ s, r (L n) ∉ leafCore P J s}) :=
    ⟨fun x => ⟨N.top x, hN' x⟩, by fun_prop⟩
  have hb'T : b'.Homotopic (G.comp T) := by
    have hmem : ∀ (t : unitInterval), -1 + 2 * (t : ℝ) ∈ Icc (-1 : ℝ) 1 := fun t =>
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    refine ⟨⟨⟨fun tx => G ⟨H (tx.2, ⟨_, hmem tx.1⟩), hGK _ (hHK _)⟩, by fun_prop⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
    · show r (L (H (x, _))) = (b' x).1
      rw [hb' x]
      exact ((congrArg r (hH x)).trans (by congr 4; exact Subtype.ext (by simp))).symm
    · show r (L (H (x, _))) = r (L (N.top x))
      rw [← hH' x]
      congr 4
      exact Subtype.ext (by norm_num)
  have hb'' : ∀ c, firstHomologyMap b' c = firstHomologyMap (G.comp T) c := fun c => by
    rw [firstHomologyMap_eq_of_homotopic hb'T]
  refine ⟨fun b hb c => ?_, fun a γm γp hγm hγp => ?_⟩
  · have hiNK : ∀ u, ∀ s, r (L (iN u)) ∉ leafCore P J s := fun u => hGK _ <| by
      rintro ⟨w, -, e⟩
      obtain ⟨y, z, -, he⟩ := (hmN u (capEmbedding w)).1 e.symm
      exact capEmbedding_mem_interior w (he ▸ capCobordism.param_mem_boundary _)
    have h1 : ((G.comp T).comp (sumLeft f 3)).Homotopic
        (b.comp (sumLeft f 0 : C(standardSurface f, standardSurface f))) := by
      have hmem : ∀ (t : unitInterval), 1 - 2 * (t : ℝ) ∈ Icc (-1 : ℝ) 1 := fun t =>
        ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
      refine ⟨⟨⟨fun tx => G ⟨iN (tx.2, ⟨_, hmem tx.1⟩), hiNK _⟩, by fun_prop⟩,
        fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
      · show r (L (iN (x, _))) = r (L (N.top (sumLeft f 3 x)))
        rw [ht₁]
        congr 3
        refine Eq.trans ?_ (productParam_top x).symm
        exact Prod.ext rfl (Subtype.ext (show 1 - 2 * (0 : ℝ) = 1 by norm_num))
      · show r (L (iN (x, _))) = (b (sumLeft f 0 x)).1
        have e : (x, (⟨1 - 2 * ((1 : unitInterval) : ℝ), hmem 1⟩ : Icc (-1 : ℝ) 1)) =
            (Cobordism.identity f).bottom x := by
          refine Eq.trans ?_ (productParam_bottom x).symm
          exact Prod.ext rfl (Subtype.ext (show 1 - 2 * (1 : ℝ) = -1 by norm_num))
        rw [hb, e, ← hb₁, hLb, hbo, hrj]
        exact congrArg M.bottom (congrArg Prod.fst (productParam_bottom _))
    rw [hb'', ← LinearMap.comp_apply, ← LinearMap.congr_fun
      (firstHomologyMap_eq_of_homotopic
        (((ContinuousMap.Homotopic.refl b).comp (homotopic_sumLeft_zero f)).trans
          (by rw [ContinuousMap.comp_id]))) c,
      ← LinearMap.congr_fun (firstHomologyMap_eq_of_homotopic h1) c]
    exact (Cobordism.firstHomologyMap_comp_apply (G.comp T) (sumLeft f 3) c).symm
  · -- through the placement of the handlebody
    let p : standardHandlebody 3 → ℝ × ℂ := fun v => handlebodyPlacement v
    have hp : IsClosedEmbedding p := by
      have := isCompact_iff_compactSpace.1 (isCompact_standardHandlebody 3)
      exact (continuousOn_iff_continuous_domRestrict.1
        continuousOn_handlebodyPlacement).isClosedEmbedding fun x y e =>
          Subtype.ext (injOn_handlebodyPlacement x.2 y.2 e)
    have hpr : ∀ y : placedComplement, (y : ℝ × ℂ) ∈ range p := fun y => by
      obtain ⟨v, hv, e⟩ := y.2.1
      exact ⟨⟨v, hv⟩, e⟩
    let back : C(placedComplement, capCobordism.carrier) :=
      ⟨fun y => capHomeomorph.symm (hp.isEmbedding.toHomeomorph.symm ⟨y, hpr y⟩), by fun_prop⟩
    have hback' : ∀ (y : placedComplement), p (capHomeomorph (back y)) = y := fun y => by
      show p (capHomeomorph (capHomeomorph.symm _)) = _
      rw [capHomeomorph.apply_symm_apply]
      exact congrArg Subtype.val
        (hp.isEmbedding.toHomeomorph.apply_symm_apply (⟨(y : ℝ × ℂ), hpr y⟩ : range p))
    have hbmem : ∀ y, ∀ s, r (L (jN (back y))) ∉ leafCore P J s := fun y s h => by
      obtain ⟨z, w, -, hw, hn, -⟩ := hcore s _ h
      refine y.2.2 (mem_iUnion.2 ⟨s.2, z, ?_⟩)
      rw [← hback' y, hjN.injective hn]
      refine toSpace.injective (hw.symm.trans ?_)
      exact ((capPlace_regionPreimage w).symm.trans (congrArg capPlace (hpre w)).symm)
    let B : C(placedComplement, {n : N.carrier // ∀ s, r (L n) ∉ leafCore P J s}) :=
      ⟨fun y => ⟨jN (back y), hbmem y⟩, by fun_prop⟩
    obtain ⟨top, htop, hclass⟩ := exists_placedTop_classes
    have htopT : (G.comp T).comp (sumRight f 3) = (G.comp B).comp top := by
      refine ContinuousMap.ext fun x => Subtype.ext ?_
      show r (L (N.top (sumRight f 3 x))) = r (L (jN (back (top x))))
      rw [ht₂]
      congr 3
      refine capHomeomorph.injective (hp.injective ?_)
      rw [hback', htop]
      show handlebodyPlacement (capHomeomorph (capCobordism.param _) : Space) = _
      rw [capHomeomorph_param]
      congr 1
      show (x : Space) + vertical - vertical = x
      rw [add_sub_cancel_right]
    have hval : ∀ (y : placedComplement), (y : ℝ × ℂ) ∈ C →
        ((G.comp B) y).1 = P.map (J 0 y) := fun y hy => by
      obtain ⟨-, h⟩ := hL0 ⟨_, hCR _ hy⟩ _ hy rfl
      show r (L (jN (back y))) = _
      rw [show back y = capEmbedding ⟨_, hCR _ hy⟩ from capHomeomorph.injective (hp.injective ?_),
        h, hri]
      rw [hback']
      refine toSpace.injective ?_
      exact ((congrArg capPlace (hpre ⟨_, hCR _ hy⟩)).trans
        (capPlace_regionPreimage ⟨_, hCR _ hy⟩)).symm
    have hcirc : ∀ (m : C(Circle, ℝ × ℂ)), (∀ z, flatYChart (Sum.inl a) (m z) ∈ placedComplement) →
        ∃ γ : C(Circle, placedComplement), ∀ z, (γ z : ℝ × ℂ) = flatYChart (Sum.inl a) (m z) :=
      fun m hmem => ⟨⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk (by
        show Continuous fun z => slotRot a (stdFlip false (m z))
        simp only [slotRot, stdFlip, Bool.false_eq_true, if_false]
        fun_prop) _⟩, fun _ => rfl⟩
    obtain ⟨gm, hgm⟩ := hcirc leafMeridianMap (flatYChart_leafMeridianMap_mem a)
    obtain ⟨gp, hgp⟩ := hcirc leafParallelMap (flatYChart_leafParallelMap_mem a)
    obtain ⟨hα, hβ⟩ := hclass a gm gp hgm hgp
    have hcl : ∀ (γ : C(Circle, {y : M.carrier // ∀ s, y ∉ leafCore P J s}))
        (g₀ : C(Circle, placedComplement)), (∀ z, (γ z).1 = ((G.comp B) (g₀ z)).1) →
        firstHomologyMap (G.comp B) (circleClass g₀) = circleClass γ := fun γ g₀ h => by
      rw [circleClass, circleClass, ← Cobordism.firstHomologyMap_comp_apply]
      congr 2
      exact ContinuousMap.ext fun z => Subtype.ext (h z).symm
    have hright : ∀ c, firstHomologyMap b' (firstHomologyMap (sumRight f 3) c) =
        firstHomologyMap (G.comp B) (firstHomologyMap top c) := fun c => by
      rw [hb'', ← Cobordism.firstHomologyMap_comp_apply, ← Cobordism.firstHomologyMap_comp_apply,
        htopT]
    refine ⟨?_, ?_⟩
    · rw [hright, hα]
      refine hcl γm gm fun z => ?_
      rw [hγm, hval _ (hgm z ▸ (hCleaf a z).2.2), hgm]
      rfl
    · rw [hright, hβ, map_neg]
      refine congrArg Neg.neg (hcl γp gp fun z => ?_)
      rw [hγp, hval _ (hgp z ▸ (hCleaf a z).2.1), hgp]
      rfl

end FiniteTypeFoundations

end
