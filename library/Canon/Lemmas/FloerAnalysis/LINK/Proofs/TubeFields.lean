/-
A height and a gradient-like field which are the models on all the solid tori of a link.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeHeight
import Canon.Lemmas.Knot.LinkFilling

/-!
# A height explicit on the tubes of a link

The solid tori of a tube about a link are disjoint, so the model heights of the components extend
together to one Morse function, with one gradient-like field which is the image of the model field
on every solid torus.

## Main definitions and results

* `FloerAnalysis.Link.compParam T i`: the `i`-th solid torus as a map of space;
* `FloerAnalysis.Link.exists_isGradientLike_tubeFields`: the function and the field.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Link

open Canon Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {n : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}

/-- The `i`-th solid torus of a tube of a link, as a map of space. -/
abbrev compParam (T : Knot.Tube L) (i : Fin n) : E3 → M.carrier := tubeParam (T.componentTube i)

/-- Two points of space have one image exactly when they belong to one component and differ by
periods. -/
theorem compParam_eq_iff (T : Knot.Tube L) {i j : Fin n} {y y' : E3} :
    compParam T i y = compParam T j y' ↔ i = j ∧ ∃ k : ℤ, periodShift k y' = y := by
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => e ▸ (tubeParam_eq_iff _).2 h⟩
  obtain rfl : i = j :=
    (T.injective (h : T i ((tubeCoords y).1, (tubeCoords y).2) = T j (_, _))).1
  exact ⟨rfl, (tubeParam_eq_iff _).1 h⟩

/-- The closed tube is met over the closed unit disc. -/
theorem compParam_mem_closedTube_iff (T : Knot.Tube L) {i : Fin n} {y : E3} :
    compParam T i y ∈ T.closedTube ↔ radialSq y ≤ 1 := by
  rw [← norm_sq_tubeCoords, pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  constructor
  · intro h
    obtain ⟨j, ⟨s, v⟩, ⟨-, hv⟩, he⟩ := mem_iUnion.1 h
    have e : v = (tubeCoords y).2 :=
      (T.injective (t := (tubeCoords y).1) (w' := (tubeCoords y).2) he).2.1
    rw [← e]
    exact mem_closedBall_zero_iff.1 hv
  · exact fun h => mem_iUnion.2 ⟨i, tubeCoords y, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩

/-- Every point of the closed tube is a value on some component over the closed unit disc. -/
theorem exists_of_mem_closedTube (T : Knot.Tube L) {x : M.carrier} (hx : x ∈ T.closedTube) :
    ∃ i y, radialSq y ≤ 1 ∧ compParam T i y = x := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  have e : compParam T i (tubeCoords.symm p) = T i p :=
    congrArg (T i) (tubeCoords.apply_symm_apply p)
  exact ⟨i, _, (compParam_mem_closedTube_iff T).1 (e ▸ hx), e⟩

/-- The points within a radius of all components form a closed set. -/
theorem isClosed_iUnion_radialSq_le (T : Knot.Tube L) (R : ℝ) :
    IsClosed (⋃ i, compParam T i '' {y | radialSq y ≤ R}) :=
  isClosed_iUnion_of_finite fun _ => isClosed_image_radialSq_le _ R

/-- One smooth function with values in the unit interval is the model height on the middle of
every solid torus. -/
theorem exists_height (T : Knot.Tube L) : ∃ g : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
    (∀ x, g x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i y, radialSq y ≤ 9 / 4 → g (compParam T i y) = modelHeight y := by
  set C : Fin n → Set M.carrier := fun i => compParam T i '' {y | radialSq y ≤ 9 / 4}
  have hC : ∀ i, IsClosed (C i) := fun _ => isClosed_image_radialSq_le _ _
  have hd : ∀ i j, i ≠ j → ∀ x ∈ C i, x ∉ C j := by
    rintro i j hij _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
    exact hij ((compParam_eq_iff T).1 h).1.symm
  choose f hfs hfI hf using fun i => Bridge.exists_height (T.componentTube i)
  set t : M.carrier → Set ℝ := fun x => {v | v ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, x ∈ C i → v = f i x}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨convex_Ioo (0 : ℝ) 1 hu.1 hv.1 ha hb hab, fun i hi => by
      rw [hu.2 i hi, hv.2 i hi, ← add_smul, hab, one_smul]⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3) ht
    fun x₀ => by
    by_cases hx : ∃ i, x₀ ∈ C i
    · obtain ⟨i, hi⟩ := hx
      refine ⟨⋂ (j : Fin n) (_ : j ≠ i), (C j)ᶜ,
        (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
          (hC j).isOpen_compl).mem_nhds (mem_iInter₂.2 fun j hj => hd i j (Ne.symm hj) _ hi),
        f i, (hfs i).contMDiffOn, fun x hx => ⟨hfI i x, fun j hj => ?_⟩⟩
      by_cases hji : j = i
      · rw [hji]
      · exact absurd hj (mem_iInter₂.1 hx j hji)
    · exact ⟨(⋃ i, C i)ᶜ, (isClosed_iUnion_of_finite hC).isOpen_compl.mem_nhds
        (fun h => hx (mem_iUnion.1 h)), fun _ => 1 / 2, contMDiffOn_const,
        fun x hx' => ⟨by norm_num, fun i hi => absurd (mem_iUnion.2 ⟨i, hi⟩) hx'⟩⟩
  refine ⟨g, g.contMDiff, fun x => (hg x).1, fun i y hy => ?_⟩
  rw [(hg _).2 i ⟨y, hy, rfl⟩]
  exact hf i y hy

/-- Every tube about a link has a Morse function with a gradient-like field which is the model
field on every closed solid torus; the only critical points in the tube are a minimum and a
saddle on each core, and all these saddles have one height. -/
theorem exists_isGradientLike_tubeFields (T : Knot.Tube L) :
    ∃ (f : M.carrier → ℝ) (X : M.carrier → E3), IsMorseFunction (𝓡 3) f ∧ IsGradientLike f X ∧
      (∀ i, IsTubeField (T.componentTube i) X) ∧
      (∀ p ∈ T.closedTube, IsCriticalPoint (𝓡 3) f p → ∃ i : Fin n, ∃ a : ℕ, a ≤ 1 ∧
        p = compParam T i (axisPoint (a * π))) ∧
      ∀ i, f (compParam T i (axisPoint ((1 : ℕ) * π))) = modelHeight (axisPoint π) := by
  obtain ⟨g, hgs, hgI, hg⟩ := exists_height T
  set C : Set M.carrier := ⋃ i, compParam T i '' {y | radialSq y ≤ 25 / 16}
  have hC : IsClosed C := isClosed_iUnion_radialSq_le T _
  have hrad : Continuous fun y : E3 => radialSq y := by unfold radialSq; fun_prop
  have hmemC : ∀ i {y}, radialSq y ≤ 25 / 16 → compParam T i y ∈ C := fun i y hy =>
    mem_iUnion.2 ⟨i, y, hy, rfl⟩
  have near : ∀ {u : M.carrier → ℝ} {R : ℝ} {i : Fin n} {y : E3}, radialSq y < R →
      (∀ z, radialSq z < R → u (compParam T i z) = modelHeight z) →
        ∀ᶠ z in 𝓝 y, u (compParam T i z) = modelHeight z := fun hy hu =>
    eventually_of_mem ((isOpen_lt hrad continuous_const).mem_nhds hy) hu
  have haxis : ∀ {i : Fin n} {y : E3}, sin (y 0) = 0 → radialSq y = 0 → ∃ a : ℕ, a ≤ 1 ∧
      compParam T i y = compParam T i (axisPoint (a * π)) := fun {i y} hs hr => by
    obtain ⟨a, k, ha, rfl⟩ := exists_periodShift_axisPoint hs hr
    exact ⟨a, ha, tubeParam_periodShift _ k _⟩
  have hnear : ∀ x ∈ C, ∀ᶠ z in 𝓝 x,
      IsCriticalPoint (𝓡 3) g z → IsNondegenerateCriticalPoint (𝓡 3) g z := by
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    refine eventually_of_mem (((isLocalDiffeomorph_tubeParam (T.componentTube i)).isOpenMap _
      (isOpen_lt hrad continuous_const)).mem_nhds (mem_image_of_mem _
        (show y ∈ {z | radialSq z < 9 / 4} from
          lt_of_le_of_lt (show radialSq y ≤ 25 / 16 from hy) (by norm_num)))) ?_
    rintro _ ⟨z, hz, rfl⟩ hc
    obtain ⟨hs, hr⟩ := (isCriticalPoint_iff_of_eventually_height
      (hgs.mdifferentiableAt (by simp)) (near hz fun w hw => hg i w hw.le)).1 hc
    obtain ⟨a, ha, e⟩ := haxis (i := i) hs hr
    obtain ⟨ψ, hψ, -⟩ := exists_isMorseChart_axis (T.componentTube i) ha fun w hw =>
      hg i w (hw.le.trans (by norm_num))
    rw [show tubeParam (T.componentTube i) z = _ from e]
    exact hψ.isNondegenerateCriticalPoint (hgs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  obtain ⟨f₁, hf₁, -, hf₁g⟩ := exists_isMorseFunction_eq_near hgs hC
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hnear fun x _ => hgI x
  obtain ⟨f, hf, hfC, -, hiff, hcharts⟩ := exists_isMorseFunction_forall_isMorseChart hf₁ hC
  have hfm : ∀ i z, radialSq z < 25 / 16 → f (compParam T i z) = modelHeight z := fun i z hz => by
    rw [hfC (hmemC i hz.le), (hf₁g _ (hmemC i hz.le)).eq_of_nhds]
    exact hg i z (hz.le.trans (by norm_num))
  have hcrit : ∀ {i y}, radialSq y < 25 / 16 →
      (IsCriticalPoint (𝓡 3) f (compParam T i y) ↔ sin (y 0) = 0 ∧ radialSq y = 0) :=
    fun {i y} hy => isCriticalPoint_iff_of_eventually_height
      (hf.1.mdifferentiableAt (by simp)) (near hy (hfm i))
  set t : (x : M.carrier) → Set (TangentSpace (𝓡 3) x) := fun x => {v | ∀ i y, radialSq y ≤ 1 →
    compParam T i y = x → v = differential (𝓡 3) (𝓡 3) (compParam T i) y (modelField y)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b _ _ hab i y hy e => by
    rw [hu i y hy e, hv i y hy e]
    exact (add_smul a b _).symm.trans (by rw [hab]; exact one_smul ℝ _)
  have hK : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  obtain ⟨X, hX, hXt⟩ := exists_isGradientLike_mem_of_forall_isMorseChart hf t ht (fun p hp => by
    by_cases hpC : p ∈ C
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hpC
      rcases (show radialSq y ≤ 25 / 16 from hy).lt_or_eq with hlt | heq
      · obtain ⟨hs, hr⟩ := (hcrit hlt).1 hp
        obtain ⟨a, ha, e⟩ := haxis (i := i) hs hr
        obtain ⟨ψ, hψ, hsrc, hlin⟩ := exists_isMorseChart_axis (T.componentTube i) ha (hfm i)
        refine ⟨a, ψ, e ▸ hψ, fun x hx v hv j y' _ hy'e => ?_⟩
        rw [hsrc] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨rfl, k, rfl⟩ := (compParam_eq_iff T).1 hy'e
        rw [differential_tubeParam_periodShift]
        refine ((isLocalDiffeomorphAt_of_mem_maximalAtlas hψ.1
          (hsrc ▸ mem_image_of_mem _ hz)).mfderivToContinuousLinearEquiv (by simp)).injective
            (hv.trans ?_)
        ext l
        exact (hlin z hz l).symm
      · have h0 := (isCriticalPoint_iff_of_eventually_height (hgs.mdifferentiableAt (by simp))
          (near (R := 9 / 4) (by rw [heq]; norm_num) fun w hw => hg i w hw.le)).1
            ((isCriticalPoint_iff_of_eventuallyEq (hf₁g _ (hmemC i hy))).1 ((hiff _).1 hp))
        linarith [h0.2]
    · obtain ⟨a, φ, hφ⟩ := hcharts p ((hiff p).1 hp) hpC
      have hpK : p ∉ T.closedTube := fun h => by
        obtain ⟨i, y, hy, rfl⟩ := exists_of_mem_closedTube T h
        exact hpC (hmemC i (hy.trans (by norm_num)))
      refine ⟨a, _, hφ.restr hK.isOpen_compl hpK fun _ _ => rfl, fun x hx v _ i y hy e => ?_⟩
      rw [φ.restr_source' _ hK.isOpen_compl] at hx
      exact absurd (e ▸ (compParam_mem_closedTube_iff T).2 hy) hx.2) fun x₀ hx₀ => by
    by_cases hxK : x₀ ∈ T.closedTube
    · obtain ⟨i, y₀, hy₀, rfl⟩ := exists_of_mem_closedTube T hxK
      obtain ⟨W, hW, hyW, hinj, V, hVs, hV⟩ := exists_localField (T.componentTube i) y₀
      set W' := W ∩ ({y | radialSq y < 25 / 16} ∩
        {y | 0 < fderiv ℝ modelHeight y (modelField y)})
      have hW' : IsOpen W' := hW.inter ((isOpen_lt hrad continuous_const).inter
        (isOpen_lt continuous_const ((contDiff_modelHeight.continuous_fderiv (by simp)).clm_apply
          contDiff_modelField.continuous)))
      have hy' : radialSq y₀ < 25 / 16 := lt_of_le_of_lt hy₀ (by norm_num)
      refine ⟨compParam T i '' W',
        ((isLocalDiffeomorph_tubeParam (T.componentTube i)).isOpenMap W' hW').mem_nhds
          (mem_image_of_mem _ ⟨hyW, hy', modelField_pos ?_⟩), V,
        hVs.mono (image_mono inter_subset_left), ?_⟩
      · by_contra! h
        exact hx₀ ((hcrit hy').2 h)
      rintro _ ⟨y, hy, rfl⟩
      rw [hV y hy.1]
      refine ⟨?_, fun j z _ e => ?_⟩
      · rw [differential_apply_image (hf.1.mdifferentiableAt (by simp)) (near hy.2.1 (hfm i))]
        exact hy.2.2
      · obtain ⟨rfl, k, rfl⟩ := (compParam_eq_iff T).1 e
        exact (differential_tubeParam_periodShift _ k y).symm
    · obtain ⟨U, hU, V, hV, hpos⟩ := exists_local_field_pos hf.1 hx₀
      exact ⟨U ∩ T.closedTubeᶜ, inter_mem hU (hK.isOpen_compl.mem_nhds hxK), V,
        hV.mono inter_subset_left, fun x hx => ⟨hpos x hx.1, fun i y hy e =>
          absurd (e ▸ (compParam_mem_closedTube_iff T).2 hy) hx.2⟩⟩
  refine ⟨f, X, hf, hX, fun i y hy => hXt _ i y hy rfl, fun p hp hc => ?_, fun i => ?_⟩
  rotate_left
  · rw [Nat.cast_one, one_mul]
    exact hfm i _ (by simp [radialSq, axisPoint_apply])
  obtain ⟨i, y, hy, rfl⟩ := exists_of_mem_closedTube T hp
  obtain ⟨hs, hr⟩ := (hcrit (lt_of_le_of_lt hy (by norm_num))).1 hc
  exact ⟨i, haxis hs hr⟩

end FloerAnalysis.Link

end
