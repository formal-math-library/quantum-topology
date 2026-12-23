/-
The sign of a holomorphic curve for frames that turn along circles of its boundary.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.BoundaryLoops
import Canon.Lemmas.BareCurves.Linear.BoundaryTwist
import Canon.Lemmas.BareCurves.Linear.NormalPlanes
import Canon.Lemmas.BareCurves.Linear.TwistSign
import Canon.Lemmas.Manifold.FrameRotationMap

/-!
# Turned frames and signs

The sign of a holomorphic curve with boundary on a threefold is defined with frames along the
boundary that close up.  If the frames turn once more along one circle of the boundary, then the
adapted rotation of the normal planes is twisted at an interior point, and the sign changes.  So
two tests of the frames that close up give signs that differ by the number of boundary circles on
which they differ.

## Main results

* `BareCurves.IsBorderedCurve.exists_flip`: frames that turn once near a boundary point.
* `BareCurves.HasSignFor.exists_mul_prod`: the signs for two tests of frames.
-/

open Filter Manifold SkeinCount SkeinsOnBranes Topology
open scoped ContDiff ComplexConjugate

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}

/-- **Frames that turn once near a boundary point** have a rotation with the other sign. -/
theorem IsBorderedCurve.exists_flip (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hA : IsAdapted J u i I f) (hf : ∀ p, i (f p).1.1 = u p ∧
      ∃ r > 0, frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r))
    {σ : ℤˣ} (hσ : HasRotationSign J i u I σ) {q : S} (hq : q ∈ (𝓡∂ 2).boundary S) {N : Set S}
    (hN : N ∈ 𝓝 q) (h12 : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 2) :
    ∃ (I' : S → E →L[ℝ] E) (d : C((𝓡∂ 2).boundary S, Circle)), IsNormalRotation J u I' ∧
      IsAdapted J u i I' ((OrientedFrameBundle.rotationMap _ _ h12).comp (d.prodMk f)) ∧
      HasRotationSign J i u I' (-σ : ℤˣ) ∧ (d ⟨q, hq⟩ : ℂ) = -1 ∧
      ∀ p, d p = 1 ∨ (p : S) = q ∨ (p : S) ∈ N ∧ (p : S) ∈ (extChartAt (𝓡∂ 2) q).source ∧
        0 < ((chartCoord q p).re - (chartCoord q q).re) * (d p : ℂ).im := by
  have hJ (p) := structureAt_structureAt hu.isAlmostComplexStructure (x := u p)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨h1, h2, e, he, heI, heb⟩ := id hA
  have hIB : IsBoundaryRotation J i u I := IsFrameFor.isBoundaryRotation (closes := fun _ => True)
    ⟨hf, fun _ => trivial⟩ hu.isSmoothEmbedding.isEmbedding.injective hI hA
  have h3 (p : (𝓡∂ 2).boundary S) : I p (frameVector i (f p) 2) =
      I p (I p (frameVector i (f p) 1)) := by
    rw [h2, map_neg, (hI.2 p _).2.1, neg_neg]
  obtain ⟨hf1, r, hr, hf2⟩ := hf ⟨q, hq⟩
  have hv : -I q (I q (frameVector i (f ⟨q, hq⟩) 1 +
      structureAt J (u q) (frameVector i (f ⟨q, hq⟩) 2))) ≠ 0 := fun h => by
    have h4 : I q (frameVector i (f ⟨q, hq⟩) 1 +
        structureAt J (u q) (frameVector i (f ⟨q, hq⟩) 2)) = 0 := by
      rw [← neg_eq_zero, ← (hI.2 q _).2.1, neg_eq_zero.1 h, map_zero]
    have h5 := hu.eq_zero_of_frame_mem_range hf1 hr.ne' hf2 (a := 1) (b := 0) (c := 0) (d := 1) (by
      simpa using (hI.2 q _).1.1 h4)
    exact one_ne_zero h5.1
  have hvI : I q (-I q (I q (frameVector i (f ⟨q, hq⟩) 1 +
      structureAt J (u q) (frameVector i (f ⟨q, hq⟩) 2)))) = -structureAt J (u q)
        (-I q (I q (frameVector i (f ⟨q, hq⟩) 1 +
          structureAt J (u q) (frameVector i (f ⟨q, hq⟩) 2)))) := by
    have h4 := h2 ⟨q, hq⟩
    have h5 := h3 ⟨q, hq⟩
    have h6 (x) := (hI.2 q x).2.2
    rw [map_neg, (hI.2 q _).2.1, neg_neg, map_neg, neg_neg]
    simp only [map_add, h6, hJ]
    rw [← h5, h4, add_comm]
  obtain ⟨T, hTe, hT0, hT1, hT2, hT3, hT4, hT5, hT6⟩ := exists_pointTwist hu hI he heI hq hv hvI
    (inter_mem hN (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := q))))
  have hdis := ((𝓡∂ 2).disjoint_interior_boundary (M := S)).le_bot
  have hne (p : (𝓡∂ 2).boundary S) : conj (T.coord p) ≠ 0 :=
    (map_ne_zero _).2 fun h => hdis ⟨T.part_subset (hT0 p h ▸ T.point_mem), p.2⟩
  have hcut (p : (𝓡∂ 2).boundary S) : (p : S) ∉ tsupport T.cut := fun h =>
    hdis ⟨T.part_subset (T.tsupport_cut h), p.2⟩
  obtain ⟨e', he', heI', heb'⟩ := T.exists_turned_eq hu hI (fun p => hTe ▸ (heI p).1) hT0
  have hpos (p) : 0 < ‖T.coord p‖ ^ 2 + T.cut p ^ 2 := by
    by_cases hp : p = T.point
    · rw [hp, T.cut_eq_one.self_of_nhds]
      positivity
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 (mt (hT0 p) hp)) 2) (sq_nonneg _)
  let d : C((𝓡∂ 2).boundary S, Circle) := Circle.unitDirection ⟨fun p => conj (T.coord p),
    Complex.continuous_conj.comp (T.contMDiff_coord.continuous.comp continuous_subtype_val)⟩ hne
  have hd (p) : (d p : ℂ) = ‖T.coord p‖ * (T.coord p)⁻¹ := by
    have h4 : (‖T.coord p‖ : ℂ) ≠ 0 := by
      simpa using hne p
    rw [Circle.coe_unitDirection]
    change conj (T.coord p) / (‖conj (T.coord p)‖ : ℂ) = _
    rw [RCLike.norm_conj, Complex.inv_def, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have hd1 (p) : frameVector i ((OrientedFrameBundle.rotationMap _ _ h12).comp (d.prodMk f) p) 1 =
      (d p : ℂ).re • frameVector (E := E) i (f p) 1 + (d p : ℂ).im • frameVector i (f p) 2 :=
    frameVector_rotationLoop i (f p) h12 (d p) 1
  have hd2 (p) : frameVector i ((OrientedFrameBundle.rotationMap _ _ h12).comp (d.prodMk f) p) 2 =
      -(d p : ℂ).im • frameVector (E := E) i (f p) 1 + (d p : ℂ).re • frameVector i (f p) 2 :=
    frameVector_rotationLoop i (f p) h12 (d p) 2
  refine ⟨T.turned, d, T.isNormalRotation_turned hu hI, ⟨fun p hp v => ?_, fun p => ?_,
      fun p => √(‖T.coord p‖ ^ 2 + T.cut p ^ 2) • e' p, isSmoothAlong_smul (fun p => ?_) he',
      fun p => ⟨?_, ?_⟩, fun p => ?_⟩,
    T.hasRotationSign_turned hu hIB hT1 hT2 hσ, ?_, fun p => ?_⟩
  · rw [T.turned_of_notMem]
    · exact h1 p hp v
    · intro h
      have h4 := (hT3 (T.tsupport_cut h)).2
      exact hp.le_bot ⟨connectedComponent_eq h4 ▸ mem_connectedComponent, hq⟩
  · rw [T.turned_of_notMem (hcut p), hd1, hd2]
    simp only [map_add, map_smul]
    rw [← h3 p, h2 p]
    module
  · exact ((Real.contDiffAt_sqrt (hpos p).ne').contMDiffAt).comp p
      ((((contDiff_norm_sq ℝ).contMDiff.comp T.contMDiff_coord).add
        ((contDiff_id.pow 2).contMDiff.comp T.contMDiff_cut)) p)
  · exact smul_ne_zero (Real.sqrt_pos.2 (hpos p)).ne' (heI' p).1
  · rw [map_smul, map_smul, (heI' p).2]
  · beta_reduce
    rw [T.turned_of_notMem (hcut p), hd1, hd2, heb' p (hcut p), hTe, heb,
      image_eq_zero_of_notMem_tsupport (hcut p), zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (norm_nonneg _), hd]
    simp only [map_add, map_smul, map_neg, map_sub, (hI.2 p _).2.2, hJ, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    module
  · rw [hd, hT5]
    simp
  · by_cases h4 : T.coord p = 1
    · left
      ext
      rw [hd, h4]
      simp
    · right
      refine ((hT6 p p.2).resolve_left h4).imp_right fun h5 => ⟨(hT4 p h4).1, h5.1, ?_⟩
      have h6 : T.coord p ≠ 0 := (map_ne_zero _).1 (hne p)
      have h7 : 0 < ‖T.coord p‖ / Complex.normSq (T.coord p) :=
        div_pos (norm_pos_iff.2 h6) (Complex.normSq_pos.2 h6)
      rw [hd, Complex.im_ofReal_mul, Complex.inv_im]
      linear_combination mul_pos h7 (neg_pos.2 h5.2)

/-- **Frames that turn once along some circles** of the boundary have a rotation with the sign that
counts these circles. -/
private theorem exists_turned (hA : IsAdapted J u i I f) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hf : ∀ p, i (f p).1.1 = u p ∧
      ∃ r > 0, frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r))
    {σ : ℤˣ} (hσ : HasRotationSign J i u I σ) {closes : C(Circle, OrientedFrameBundle o) → Prop}
    (h : IsSpinTest closes) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ)
    {c : Fin n → C(Circle, (𝓡∂ 2).boundary S)}
    (hc : ∀ k t, (c k (Circle.exp (2 * Real.pi * t)) : S) = γ k t) (F : Finset (Fin n)) :
    ∃ (I' : S → E →L[ℝ] E) (f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)),
      IsNormalRotation J u I' ∧ (∀ p, i (f' p).1.1 = u p ∧
        ∃ r > 0, frameVector i (f' p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
      IsAdapted J u i I' f' ∧ HasRotationSign J i u I' (σ * (-1) ^ F.card : ℤˣ) ∧
      ∀ j, closes (f'.comp (c j)) ↔ (closes (f.comp (c j)) ↔ j ∉ F) := by
  classical
  have h12 : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 2 := (Equiv.injective _).ne (by simp)
  induction F using Finset.induction with
  | empty => exact ⟨I, f, hI, hf, hA, by simpa using hσ, by simp⟩
  | insert k F hk ih =>
    obtain ⟨I', f', h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨N, hN, hd⟩ := hγ.exists_degree_eq hc k
    obtain ⟨I'', d, g1, g2, g3, g4, g5⟩ := hu.exists_flip h1 h3 h2 h4 ((hγ.1 k).2 0).2.1 hN h12
    have h0 : c k 1 = ⟨γ k 0, ((hγ.1 k).2 0).2.1⟩ := Subtype.ext
      ((congrArg (fun z => (c k z : S)) (by rw [mul_zero, Circle.exp_zero])).symm.trans (hc k 0))
    obtain ⟨e1, e2⟩ := hd d (h0 ▸ g4) fun p => (g5 p).imp_right (.imp_right fun h => ⟨h.1, h.2.2⟩)
    refine ⟨I'', (OrientedFrameBundle.rotationMap _ _ h12).comp (d.prodMk f'), g1,
      fun p => ⟨(h2 p).1, ?_⟩, g2, ?_, fun j => ?_⟩
    · obtain ⟨r, hr, h6⟩ := (h2 p).2
      exact ⟨r, hr, (frameVector_rotationLoop i (f' p) h12 (d p) 0).trans h6⟩
    · rw [Finset.card_insert_of_notMem hk, pow_succ, mul_neg_one, mul_neg]
      exact g3
    · by_cases hj : j = k
      · subst hj
        let ρ : C(Circle × OrientedFrameBundle o, OrientedFrameBundle o) :=
          OrientedFrameBundle.rotationMap _ _ h12
        let r : C(Circle, Circle) := ⟨fun z => z ^ (-1 : ℤ), continuous_zpow (-1)⟩
        have h6 := (ContinuousMap.Homotopic.refl ρ).comp ((Circle.homotopic_of_degree_eq
          (e1.trans (Circle.degree_zpow (-1)).symm)).prodMk (.refl (f'.comp (c j))))
        have h7 := h.turn (f'.comp (c j)) (ρ.comp (r.prodMk (f'.comp (c j)))) (-1) fun z => rfl
        have h8 : closes ((ρ.comp (d.prodMk f')).comp (c j)) ↔ _ :=
          ⟨h.of_homotopic _ _ h6, h.of_homotopic _ _ h6.symm⟩
        rw [h8, h7, h5]
        have h9 : ¬Even (-1 : ℤ) := by decide
        simp [h9, hk]
      · have h6 : ((OrientedFrameBundle.rotationMap _ _ h12).comp (d.prodMk f')).comp (c j) =
            f'.comp (c j) := by
          ext1 z
          refine (congrArg (fun w => OrientedFrameBundle.rotationMap _ _ h12 (w, f' (c j z)))
            (e2 j hj z)).trans (OrientedFrameBundle.rotationMap_one _ _ h12 _)
        rw [h6, h5, Finset.mem_insert, or_iff_right hj]

/-- **The signs of a curve for two tests of frames** differ by the boundary circles on which the
tests of the frames `b` along them differ. -/
theorem HasSignFor.exists_mul_prod {closes₁ closes₂ : C(Circle, OrientedFrameBundle o) → Prop}
    {σ : ℤˣ} (h : HasSignFor J i closes₁ u σ) (hu : IsBorderedCurve J i u)
    (h₂ : IsSpinTest closes₂) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) :
    ∃ b : Fin n → C(Circle, OrientedFrameBundle o),
      (∀ j t, i (b j (Circle.exp (2 * Real.pi * t))).1.1 = u (γ j t)) ∧
      ∀ δ : Fin n → ℤˣ, (∀ j, δ j = 1 ↔ (closes₁ (b j) ↔ closes₂ (b j))) →
        HasSignFor J i closes₂ u (σ * ∏ j, δ j) := by
  classical
  obtain ⟨c, hc, hcl⟩ := hγ.exists_circles
  obtain ⟨hJ, I, f, hI, hf, hA, hσ⟩ := hasSignFor_iff.1 h
  refine ⟨fun j => f.comp (c j), fun j t => ((hf.1 _).1.trans (congrArg u (hc j t))),
    fun δ hδ => ?_⟩
  obtain ⟨I', f', h1, h3, h4, h5, h6⟩ := exists_turned hA hu hI hf.1 hσ h₂ hγ hc
    (Finset.univ.filter fun j => ¬closes₂ (f.comp (c j)))
  refine hasSignFor_iff.2 ⟨hJ, I', f', h1, ⟨h3, fun ρ => ?_⟩, h4, ?_⟩
  · obtain ⟨k, m, h7⟩ := hcl ρ
    refine h₂.of_homotopic _ _ ((ContinuousMap.Homotopic.refl f').comp h7.symm)
      (h₂.pow (f'.comp (c k)) m ?_)
    simp [h6]
  · have h7 : ∏ j, δ j = (-1) ^ (Finset.univ.filter fun j => ¬closes₂ (f.comp (c j))).card := by
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h8 := (hδ j).trans (iff_true_left (hf.2 (c j)))
      split_ifs with h9
      · exact h8.2 h9
      · exact (Int.units_eq_one_or (δ j)).resolve_left fun h => h9 (h8.1 h)
    rwa [h7]

end BareCurves
