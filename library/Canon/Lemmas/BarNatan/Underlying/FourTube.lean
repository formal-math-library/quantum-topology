/-
The cobordisms that underlie the surfaces of the relation `4Tu`.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.InsideChange
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineEnds
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeDegree
import Canon.Lemmas.BarNatan.Underlying.Neck

/-!
# The relation `4Tu` and the underlying cobordisms

A round tube between two sheets of a surface in the cylinder is a tube between two pieces of the
abstract cobordism that underlies the surface.  In the relation `4Tu` a surface meets a ball in four
discs, and a tube is put between one of them and the next.

## Main results

* `BarNatan.Underlying.HasPieces.isUnderlying_implant_tube`: a round tube between two sheets.
* `BarNatan.Underlying.exists_isUnderlying_join`: the four surfaces of the relation.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3 ComparisonTheorems.WehrliEmbedded FurtherNotions.AnnularCobordism
open RefinedNotions.EmbeddedLocal

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {W : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ}

/-- The cobordisms between two curves as the surfaces of a tube theory, without classes. -/
def cobordismTheory (B S' S : Set ℂ) : TubeTheory (interior solidCylinder) Unit where
  IsSurface U := IsCobordism B S' S U ∧ IsVertical U
  cls _ := 0
  isOpen := isOpen_interior
  isClosed h := h.1.2.2.1.isClosed
  isSurfaceAt h _ hp := isSurfaceAt_of_isNeatSurface h.1.2.2.2.2.1 hp.1 hp.2
  change h hF hs hK hKΩ hFU := isCobordism_change h.1 h.2 hF hs hK hKΩ hFU
  cls_eq_of_isotopicIn _ _ _ := rfl
  cls_eq_zero_of_sphere _ _ _ := rfl
  cls_fourTube _ _ _ _ := rfl

/-- The model of a tube joins the components of two sheets. -/
theorem exists_isTube_modelTube (hW : IsCobordism (range b) S' S W)
    (hC : IsCobordism (range b) S' S (implant f W modelTube))
    (hf : IsWindow (interior solidCylinder) f) (h : f ⁻¹' W = planes 2) :
    ∃ K L₀ L₁, IsTube (implant f W modelTube) W K L₀ L₁ ∧ f (1, 0) ∈ L₀ ∧ f (2, 0) ∈ L₁ := by
  have := locallyConnectedSpace_of_isCobordism hC
  have := locallyConnectedSpace_of_isCobordism hW
  have hf' := hf.contDiff.continuous
  obtain ⟨B, hB, hBf, hout, fA, fD, fI, hχ⟩ := exists_core_modelTube hf h
  have hp : ∀ c : ℝ, IsConnected (f '' {q : ℂ × ℝ | q.1.re = c}) := fun c =>
    ⟨⟨_, mem_image_of_mem f (show ((c, 0) : ℂ × ℝ).1.re = c from rfl)⟩,
      ((convex_hyperplane (𝕜 := ℝ) (f := fun q : ℂ × ℝ => q.1.re)
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).isLinear c).isPreconnected).image f
          hf'.continuousOn⟩
  have hA : IsConnected (implant f W modelTube ∩ range f) := by
    have h1 : implant f W modelTube ∩ range f = f '' modelTube := by
      rw [← image_preimage_eq_inter_range]
      exact congrArg _ (Set.ext fun q => mem_implant hf.injective)
    have h2 := isConnected_iff_connectedSpace.1 isConnected_neck
    rw [h1]
    exact IsConnected.image (isConnected_iff_connectedSpace.2
      (modelTubeHomeomorph.symm.surjective.connectedSpace modelTubeHomeomorph.symm.continuous)) f
        hf'.continuousOn
  have hD : W ∩ range f = f '' {q | q.1.re = 1} ∪ f '' {q | q.1.re = 2} := by
    rw [← image_preimage_eq_inter_range, h, ← image_union]
    congr 1
    ext q
    simp [planes, one_add_one_eq_two]
  obtain ⟨K, hK, L₀, hL₀, L₁, hL₁, -, h₀, h₁, hP, hKL, hN⟩ := exists_pieces_of_core
    hC.2.2.1.isClosed hW.2.2.1.isClosed hf.isOpenEmbedding.isOpen_range hB.isClosed hBf hout hA hD
    (hp 1) (hp 2) fA fD fI hχ
  obtain ⟨N, hKN⟩ := exists_isHomologyFinite_of_mem_pieces hC hK
  exact ⟨K, L₀, L₁, ⟨hK, hL₀, hL₁, hP, border_eq_of_sdiff_eq
    (hBf.trans (hf.range_subset.trans interior_solidCylinder.subset)) hKL, (hN N hKN).2⟩,
    h₀ (mem_image_of_mem f (by simp)), h₁ (mem_image_of_mem f (by simp))⟩

/-- **A round tube between two sheets** is a tube between two pieces of the underlying
cobordism. -/
theorem HasPieces.isUnderlying_implant_tube {hb : StrictMono fun i => (b i).arg}
    {hS : IsSmoothing (range b) S} {hS' : IsSmoothing (range b) S'} [Fintype (pieces W)]
    {P : Pieces (smoothing hb hS) (smoothing hb hS') (pieces W)} (hP : HasPieces hb hS hS' W P)
    (hW : (cobordismTheory (range b) S' S).IsSurface W) (hf : IsWindow (interior solidCylinder) f)
    (h : f ⁻¹' W = planes 2) {a c : pieces W} (ha : f (1, 0) ∈ (a : Set (ℂ × ℝ)))
    (hc : f (2, 0) ∈ (c : Set (ℂ × ℝ))) :
    IsUnderlying hb hS hS' (implant f W tube) (P.join a c) := by
  have hT := (cobordismTheory (range b) S' S).isSurface_implant_tubedPlanes (i := 0) hW hf h
    (by norm_num)
  rw [tubedPlanes_two_zero] at hT
  have hi := isotopicIn_tube.implant hf (U := W)
  obtain ⟨Θ, hΘ, hΘ'⟩ := id hi
  have hM := (cobordismTheory (range b) S' S).isSurface_image hT hΘ 1
  rw [show Θ 1 '' implant f W tube = implant f W modelTube from Subset.antisymm
    (image_subset_iff.2 fun p hp => (hΘ' p).2 hp) fun p hp => by
      obtain ⟨q, rfl⟩ := (hΘ.bijective 1).2 p
      exact mem_image_of_mem _ ((hΘ' q).1 hp)] at hM
  obtain ⟨K, L₀, L₁, hK, h₀, h₁⟩ := exists_isTube_modelTube hW.1 hM.1 hf h
  have key : ∀ {L p} {d : pieces W}, L ∈ pieces W → p ∈ L → p ∈ (d : Set (ℂ × ℝ)) → L = d :=
    fun hL hp hd => eq_of_mem_pieces hL (Subtype.coe_prop _) hp hd
  obtain rfl := key hK.mem_left h₀ ha
  obtain rfl := key hK.mem_right h₁ hc
  exact (hK.isUnderlying hM.1 hW.1 hP).of_boundaryIsotopic hM.1 hT.1 hi.symm.boundaryIsotopic

/-- **The cobordisms that underlie the four surfaces of `4Tu`**: one abstract surface with a tube
between two of four pieces, one piece and the next. -/
theorem exists_isUnderlying_join {C : Fin 4 → Set (ℂ × ℝ)} {hb : StrictMono fun i => (b i).arg}
    {hS : IsSmoothing (range b) S} {hS' : IsSmoothing (range b) S'}
    (hC : ∀ j, IsCobordism (range b) S' S (C j)) (hv : IsVertical (C 0))
    (hf : IsWindow (interior solidCylinder) f)
    (h : ∀ j, ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, f (Complex.I ^ (j : ℕ) * q.1, q.2) ∈ C j ↔
      (q.1.re * q.1.im) ^ 2 = 1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2))
    (hout : ∀ j, C j \ f '' closedBall 0 4 = C 0 \ f '' closedBall 0 4) :
    ∃ (I : Type) (_ : Fintype I) (P : Pieces (smoothing hb hS) (smoothing hb hS') I)
      (a : Fin 4 → I), ∀ j, IsUnderlying hb hS hS' (C j) (P.join (a j) (a (j + 1))) := by
  have h0 : ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, f q ∈ C 0 ↔ (q.1.re * q.1.im) ^ 2 =
      1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2) := fun q hq => by
    have h1 := h 0 q hq
    rwa [show ((0 : Fin 4) : ℕ) = 0 from rfl, pow_zero, one_mul] at h1
  -- the surface with the four sheets
  obtain ⟨A, hA, hA1, hA2, hA3, -⟩ := exists_arm
  have hAb : ∀ q, A q ∈ closedBall (0 : ℂ × ℝ) 4 := fun q => hA.range_subset (mem_range_self q)
  have hfA : IsWindow (interior solidCylinder) (f ∘ A) := isWindow_comp (O := univ)
    ⟨hA.contDiff, hA.injective, hA.bijective_fderiv, subset_univ _⟩ isOpen_univ
    hf.contDiff.contDiffOn hf.injective.injOn (fun q _ => hf.bijective_fderiv q)
    fun q _ => hf.range_subset (mem_range_self q)
  have hp : planes 2 = somePlanes 2 fun _ => True := by
    ext q
    simp [planes, somePlanes]
  set W := implant (f ∘ A) (C 0) (planes 2)
  have hW : (cobordismTheory (range b) S' S).IsSurface W :=
    (cobordismTheory (range b) S' S).isSurface_implant ⟨hC 0, hv⟩ hfA (hp ▸ isClosed_somePlanes _)
      (fun p h => hp ▸ isSurfaceAt_somePlanes (hp ▸ h)) (isCompact_closedBall 0 3) fun q hq => by
        rw [comp_apply, h0 _ (hAb q), hA2, ← tubedPlanes_two_zero,
          mem_tubedPlanes_iff (by norm_num) (by simpa using hq)]
  have hWf : ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, f q ∈ W ↔ (q.1.re * q.1.im) ^ 2 = 1 := fun q hq => by
    by_cases hqA : q ∈ range A
    · obtain ⟨x, rfl⟩ := hqA
      rw [hA1]
      refine (mem_implant hfA.injective).trans ?_
      simp [planes, one_add_one_eq_two]
    · rw [← hA3 q hqA, ← h0 q hq]
      exact mem_implant_of_notMem fun ⟨x, hx⟩ => hqA ⟨x, hf.injective hx⟩
  obtain ⟨g, hg⟩ := exists_fourTubeWindows hf hWf
  simp only [tubedPlanes_two_zero] at hg
  -- the four surfaces are this surface with a round tube
  have hCg : ∀ j : Fin 4, C j = implant (g j) W tube := fun j => by
    obtain ⟨-, -, -, h1, h2⟩ := hg j
    ext p
    by_cases hpf : p ∈ f '' closedBall 0 4
    · obtain ⟨q, hq, rfl⟩ := hpf
      have hI : Complex.I ^ (j : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      have hq' : ((Complex.I ^ (j : ℕ))⁻¹ * q.1, q.2) ∈ closedBall (0 : ℂ × ℝ) 4 := by
        simpa [Prod.norm_def] using hq
      have h3 := (h j _ hq').trans (h1 _ hq').symm
      rwa [mul_inv_cancel_left₀ hI] at h3
    · have h3 : p ∈ C 0 ↔ p ∈ W := (mem_implant_of_notMem fun ⟨x, hx⟩ =>
        hpf ⟨_, hAb x, hx⟩).symm
      have h4 := Set.ext_iff.1 (hout j) p
      have h5 := Set.ext_iff.1 h2 p
      simp only [mem_sdiff, hpf, not_false_eq_true, and_true] at h4 h5
      rw [h4, h3, h5]
  have := locallyConnectedSpace_of_isCobordism hW.1
  have hI := (finite_pieces hW.1.2.2.1).fintype
  obtain ⟨P, hP⟩ := exists_hasPieces (hb := hb) (hS := hS) (hS' := hS') hW.1
  have h12 : ∀ (j : ℕ) (x : ℝ), x = 1 ∨ x = 2 → g j (x, 0) ∈ W := fun j x hx => by
    have h1 : ((x, 0) : ℂ × ℝ) ∈ g j ⁻¹' W := by
      rw [(hg j).2.1]
      simpa [planes, one_add_one_eq_two] using hx
    exact h1
  refine ⟨pieces W, hI, P, fun j =>
    ⟨_, mem_image_of_mem (connectedComponentIn W) (h12 j 2 (.inr rfl))⟩, fun j => ?_⟩
  rw [hCg, P.join_comm]
  refine hP.isUnderlying_implant_tube hW (hg j).1 (hg j).2.1 ?_
    (mem_connectedComponentIn (h12 j 2 (.inr rfl)))
  -- the path from one segment to the next, on the sheet between them
  have hI4 : Complex.I ^ ((j + 1 : Fin 4) : ℕ) = Complex.I ^ (j : ℕ) * Complex.I := by
    rw [← pow_succ]
    fin_cases j
    exacts [rfl, rfl, rfl, Complex.I_pow_four.symm]
  let γ : ℝ → ℂ × ℝ := fun t => f (Complex.I ^ (j : ℕ) * (-t + t⁻¹ * Complex.I), 0)
  have hγ : IsPreconnected (γ '' Icc (1 / 2) 2) := by
    refine isPreconnected_Icc.image γ (hf.contDiff.continuous.comp_continuousOn
      (ContinuousOn.prodMk ?_ continuousOn_const))
    exact continuousOn_const.mul (Complex.continuous_ofReal.neg.continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv₀.mono fun t ht =>
        (lt_of_lt_of_le (by norm_num) ht.1).ne')).mul continuousOn_const))
  have hγW : γ '' Icc (1 / 2) 2 ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    refine (hWf _ ?_).2 ?_
    · rw [mem_closedBall_zero_iff, Prod.norm_def, norm_mul, norm_pow, Complex.norm_I, one_pow,
        one_mul]
      refine max_le ?_ (by simp)
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg ht0.le,
        Complex.norm_of_nonneg (inv_nonneg.2 ht0.le)]
      have h3 : t⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith [ht.1])
      linarith [ht.2]
    · rw [sq_re_mul_im_I_pow_mul]
      have h3 : (-(t : ℂ) + (t⁻¹ : ℝ) * Complex.I).re * (-(t : ℂ) + (t⁻¹ : ℝ) * Complex.I).im =
          -1 := by simp [ht0.ne']
      rw [h3, neg_one_sq]
  have h1 : g j ((1 : ℝ), 0) = γ (1 / 2) := by
    rw [(hg j).2.2.1 1 (by norm_num [abs_le])]
    simp only [γ]
    norm_num
  have h2 : g (j + 1 : Fin 4) ((2 : ℝ), 0) = γ 2 := by
    rw [(hg _).2.2.1 2 (by norm_num [abs_le]), hI4, mul_assoc]
    simp only [γ]
    congr 3
    push_cast
    linear_combination (2 : ℂ) * Complex.I_mul_I
  exact hγ.subset_connectedComponentIn ⟨2, by norm_num, h2.symm⟩ hγW
    ⟨1 / 2, by norm_num, h1.symm.trans (by rw [Complex.ofReal_one])⟩

end BarNatan.Underlying

end
