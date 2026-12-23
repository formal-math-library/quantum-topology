/-
A summand of the three parallels which is not zero.
-/
import Canon.Lasagna.Cable.Proofs.HandleMapsExist
import Canon.Lasagna.CabledHomology.Proofs.KhRTwo
import Canon.Lemmas.Lasagna.CoreFilling.FramingMove
import Canon.Lemmas.Lasagna.Transport.Embedding
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.NoShift.Embedding
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.NoShift.Nonzero

/-!
# A surviving class of three parallels

The cable of the three parallels with one strand each, the last one against the others, is the
cable of the great circle with two parallels and a reversed one, and the embedding of the
handlebodies takes cores to cores.  So the class that survives there survives here.

## Main results

* `FoamCat.KirbyColour.StatementNotions.cable_oneEach`: the two cables are one.
* `FoamCat.KirbyColour.StatementNotions.gradedPiece_oneEach_ne_bot`: the summand is not zero.
-/

open Set Metric Function
open scoped Topology ContDiff Manifold DirectSum

noncomputable section

namespace FoamCat.KirbyColour.StatementNotions

open Lasagna

/-- One strand on each component, the last one against it. -/
abbrev oneEach : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (![1, 1, 0], ![0, 0, 1])

/-- The class of these copies. -/
abbrev mixedClass : Fin 3 → ℤ := ![1, 1, -1]

theorem oneEach_class (i : Fin 3) : ((oneEach.1 i : ℤ) - oneEach.2 i) = mixedClass i := by
  fin_cases i <;> rfl

/-- The strand on each component. -/
def eachStrand : Fin 3 → Strand oneEach :=
  ![⟨0, Sum.inl ⟨0, by decide⟩⟩, ⟨1, Sum.inl ⟨0, by decide⟩⟩, ⟨2, Sum.inr ⟨0, by decide⟩⟩]

/-- The strands of two parallels and a reversed one. -/
def tripleStrand : Fin 3 → Strand threeStrands :=
  ![⟨0, Sum.inl ⟨0, by decide⟩⟩, ⟨0, Sum.inl ⟨1, by decide⟩⟩, ⟨0, Sum.inr ⟨0, by decide⟩⟩]

theorem eachStrand_surjective (a : Strand oneEach) : ∃ j, eachStrand j = a := by
  revert a
  decide

theorem tripleStrand_surjective (a : Strand threeStrands) : ∃ j, tripleStrand j = a := by
  revert a
  decide

theorem eachStrand_fst (j : Fin 3) : (eachStrand j).1 = j := by fin_cases j <;> rfl

theorem tripleStrand_fst (j : Fin 3) : (tripleStrand j).1 = 0 := Subsingleton.elim _ _

theorem point_eachStrand (j : Fin 3) : (eachStrand j).point = ownPoint j := by
  fin_cases j <;> simp [eachStrand, ownPoint, Strand.point]

theorem point_tripleStrand (j : Fin 3) : (tripleStrand j).point = centre j := by
  fin_cases j <;> simp [tripleStrand, centre, Strand.point]

theorem direction_tripleStrand (j : Fin 3) :
    (tripleStrand j).direction = (eachStrand j).direction := by
  fin_cases j <;> simp [tripleStrand, eachStrand, Strand.direction]

theorem strandCurve_eachStrand (j : Fin 3) :
    strandCurve plainTube (eachStrand j) = strandCurve baseTube (tripleStrand j) := by
  funext t
  rw [strandCurve, strandCurve, eachStrand_fst, tripleStrand_fst, point_eachStrand,
    point_tripleStrand, direction_tripleStrand, plainTube_apply, bump_ownPoint]

/-- The fields of the small tubes at the strands are those of the great tube. -/
theorem parallelField_plainTube (j : Fin 3) (t : ℝ) :
    plainTube.parallelField (ownPoint j) Complex.I j t =
      baseTube.parallelField (centre j) Complex.I 0 t := by
  have hd : fderiv ℝ (bump j) (ownPoint j) = ContinuousLinearMap.id ℝ ℂ :=
    (hasFDerivAt_shift_self _ _).fderiv
  show tangentMap _ _ (baseTube 0 ∘ coord false j) ⟨(t, ownPoint j), ((0 : ℝ), Complex.I)⟩ =
    tangentMap _ _ (baseTube 0) ⟨(t, centre j), ((0 : ℝ), Complex.I)⟩
  rw [tangentMap_comp_at _ ((baseTube.contMDiff 0).mdifferentiable (by simp) _)
    ((contMDiff_coord false j).mdifferentiable (by simp) _)]
  refine congrArg _ (Bundle.TotalSpace.ext (Prod.ext rfl (bump_ownPoint j)) (heq_of_eq ?_))
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (coord false j) (t, ownPoint j)
    ((0 : ℝ), Complex.I) = _
  rw [(hasMFDerivAt_coord false j (t, ownPoint j)).mfderiv]
  refine Prod.ext ?_ ?_
  · show (sign false : ℝ) * (0 : ℝ) = 0
    exact mul_zero _
  · show fderiv ℝ (bump j) (ownPoint j) Complex.I = Complex.I
    rw [hd]
    rfl

/-- **The two cables are one.** -/
theorem cable_oneEach : cable plainTube oneEach = cable baseTube threeStrands := by
  have ht : (cable plainTube oneEach).tangents = (cable baseTube threeStrands).tangents := by
    ext v
    constructor
    · rintro ⟨a, t, c, hc, rfl⟩
      obtain ⟨j, rfl⟩ := eachStrand_surjective a
      exact ⟨tripleStrand j, t, c, hc, by rw [strandCurve_eachStrand]⟩
    · rintro ⟨a, t, c, hc, rfl⟩
      obtain ⟨j, rfl⟩ := tripleStrand_surjective a
      exact ⟨eachStrand j, t, c, hc, by rw [strandCurve_eachStrand]⟩
  have hf : (cable plainTube oneEach).framing = (cable baseTube threeStrands).framing := by
    have key : ∀ j t, plainTube.parallelField (eachStrand j).point Complex.I (eachStrand j).1 t =
        baseTube.parallelField (tripleStrand j).point Complex.I (tripleStrand j).1 t := by
      intro j t
      rw [point_eachStrand, point_tripleStrand, eachStrand_fst, tripleStrand_fst,
        parallelField_plainTube]
    ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      obtain ⟨j, rfl⟩ := eachStrand_surjective a
      exact ⟨tripleStrand j, t, key j t⟩
    · rintro ⟨a, t, rfl⟩
      obtain ⟨j, rfl⟩ := tripleStrand_surjective a
      exact ⟨eachStrand j, t, (key j t).symm⟩
  revert ht hf
  generalize cable plainTube oneEach = K
  generalize cable baseTube threeStrands = K'
  cases K
  cases K'
  rintro ⟨⟩ ⟨⟩
  rfl

/-- The classes of equal cables in equal fillings are equal. -/
theorem mk_eq_mk_of_link_eq {F : Type} [CommRing F] {A : Theory.{0} F 2} {W : Type}
    [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {g : EuclideanSpace ℝ (Fin 4) → W} {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {η : Fin m → ℂ × ℂ → W} {k : (Fin m → ℕ) × (Fin m → ℕ)} {H : HandleChart o g η T} {r : ℝ}
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hW : IsHandleMaps o T g η) (hC : H.IsCores r C) {K : SphereLink} (hK : K = cable T k)
    (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => K)
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (r • p))
    (hS : G.surface.carrier = H.coreCarrier k r) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    (SkeinModule.mk ⟨1, fun _ => K, G, fun _ => d, fun _ => hK ▸ v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ := by
  subst hK
  exact hC.mk_eq_of_carrier hW hb hS (fun _ => d) fun _ => v

/-- **The summand of the three parallels at the class `(1, 1, -1)` in the bidegree `(0, -1)`
is not zero.** -/
theorem gradedPiece_oneEach_ne_bot {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
    (hA : A.IsKhRTwo) : CabledHomology.gradedPiece A plainTube mixedClass (0, -1) ≠ ⊥ := by
  obtain ⟨v, hv⟩ := exists_mk_ne_zero hA (T := baseTube)
    (Knot.SphereTube.sphereLinkingNumber_corePair_tube (-1))
  refine (Submodule.ne_bot_iff _).2 ⟨CabledHomology.mk oneEach oneEach_class (0, 2)
    (cable_oneEach ▸ v), Submodule.subset_span ⟨oneEach, oneEach_class, (0, 2), _, ?_, rfl⟩,
    fun h0 => hv ?_⟩
  · simp [Fin.sum_univ_three]
  obtain ⟨W, _, _, _, _, o, g, η, hW⟩ := exists_isHandleMaps plainTube
  obtain ⟨W', _, _, _, _, o', g', η', hW'⟩ := exists_isHandleMaps baseTube
  have : CompactSpace W' := hW'.compactSpace
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨H, C, hC, hCc⟩ := hW.exists_isCoreFilling oneEach hr
  obtain ⟨H', C', hC', hCc'⟩ := hW'.exists_isCoreFilling threeStrands hr
  obtain ⟨f, hfi, hfl, hball, hchart⟩ := exists_parallelsEmbedding hW H hW' H'
  have hfs : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior W) := fun x hx =>
    (hfl x hx).1.contMDiffAt.contMDiffWithinAt
  obtain ⟨G, hG, -, -⟩ := C.exists_image_of_subset (o' := o')
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)) hfs hfi (fun x hx => (hfl x hx).2.2)
    (fun x hx => (hfl x hx).2.1) C.support_subset_interior
  obtain ⟨Φ, hΦ, -⟩ := SkeinModule.exists_linearMap_of_embedding (A := A) hfs hfi
    (fun x hx => (hfl x hx).2.2) fun x hx => (hfl x hx).2.1
  obtain ⟨κ, -, Ψ, -, -, hc⟩ := hW.exists_isHandleCoordinates_equiv_of_isKhRTwo hA
  obtain ⟨κ', -, Ψ', -, -, hc'⟩ := hW'.exists_isHandleCoordinates_equiv_of_isKhRTwo hA
  have hC0 : (SkeinModule.mk ⟨1, fun _ => cable plainTube oneEach, C, fun _ => (0, 2),
      fun _ => cable_oneEach ▸ v⟩ : SkeinModule A o _) = 0 := by
    rw [← hc oneEach mixedClass oneEach_class (0, 2) _ C hCc, h0, map_zero, map_zero]
  have hG0 := (hΦ _ G hG).symm.trans ((congrArg Φ hC0).trans (map_zero Φ))
  have hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball 0).toFun p = g' ((1 / 2 : ℝ) • p) := fun p hp => by
    rw [hG.1 0 p hp, hC.2.1 p hp, hball]
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    linarith [mem_closedBall_zero_iff.1 hp]
  have hS : G.surface.carrier = H'.coreCarrier threeStrands (1 / 2) := by
    rw [← hG.2.1, hC.2.2.1]
    have hdom : ∀ (j : Fin 3) (w : ℂ), ‖w‖ ≤ 2 - 1 / 2 →
        f (H j (w, ownPoint j)) = H' 0 (w, centre j) := fun j w hw => by
      rw [hchart j _ ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by
        rw [← point_eachStrand]
        exact (eachStrand j).norm_point_lt)⟩]
      rw [thin, bump_ownPoint]
    ext y
    constructor
    · rintro ⟨_, ⟨a, w, hw, rfl⟩, rfl⟩
      obtain ⟨j, rfl⟩ := eachStrand_surjective a
      refine ⟨tripleStrand j, w, hw, ?_⟩
      rw [eachStrand_fst, point_eachStrand, tripleStrand_fst, point_tripleStrand, hdom j w hw]
    · rintro ⟨a, w, hw, rfl⟩
      obtain ⟨j, rfl⟩ := tripleStrand_surjective a
      refine ⟨_, ⟨eachStrand j, w, hw, rfl⟩, ?_⟩
      rw [eachStrand_fst, point_eachStrand, tripleStrand_fst, point_tripleStrand, hdom j w hw]
  have hmk := (mk_eq_mk_of_link_eq hW' hC' cable_oneEach G hb hS (0, 2) v).symm.trans hG0
  rw [← hc' threeStrands _ threeStrands_class (0, 2) v C' hCc'] at hmk
  exact DirectSum.of_injective _ ((Ψ'.map_eq_zero_iff.1 hmk).trans (map_zero _).symm)

end FoamCat.KirbyColour.StatementNotions

end
