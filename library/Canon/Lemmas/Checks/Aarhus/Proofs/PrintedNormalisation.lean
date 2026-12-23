/-
The Århus integral with one `ν` on every strand and no further factor is no invariant.
-/
import Canon.Aarhus.Proofs
import Canon.Aarhus.Proofs.RationalSurgery.HopfValue
import Canon.Lemmas.Aarhus.UnitIntegral
import Canon.Lemmas.Checks.Aarhus.Proofs.ParallelWheels
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Knot.LinkingNumber
import Canon.RozanskyWitten.Proofs.RWKKT.Algebra.Presentations

/-!
# The Århus integral without the factor of the closing strands

The normalised Kontsevich integral `Ž(T)` of a string link has a copy of `ν` on every strand and
moreover the parallels of one `ν`, the integral of the strands that close the string link up.  With
the copies of `ν` on the strands alone the Århus integral is no invariant: for two strands the
parallels change its term of degree one by the sum of the entries of the inverse linking matrix
times the theta graph divided by `-48`, and this sum changes its sign when one component of the Hopf
link with framings zero is reversed.  So the three-sphere has two values.

## Main definitions

* `Checks.PrintedNormalisation.strandSeries`: `Z(T)` with a copy of `ν` on every strand.
* `Checks.PrintedNormalisation.integral`: the normalised integral computed from it.

## Main results

* `Checks.PrintedNormalisation.component_one_preIntegral`: the two terms of degree one.
* `Checks.PrintedNormalisation.integral_hopfLink_ne`: **the integral depends on the orientations of
  the components.**
* `Checks.PrintedNormalisation.not_forall_isValue_eq`: **it is no invariant of manifolds.**
-/

open scoped Manifold

noncomputable section

namespace Checks.PrintedNormalisation

open Aarhus Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram GradedCompletion Kontsevich
  Kontsevich.stringLinkIntegral ConjectureProofs.RWKKT ConjectureProofs.RWKKT.Gluing

variable {m : ℕ}

/-- A copy of `ν` joined to every strand of the list. -/
def withNu (l : List (Fin m))
    (Y : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval))) :
    GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval)) :=
  GradedCompletion.mk _ fun d =>
    ⟨l.foldr (fun i y => normalize i 1 y) (fun e => component _ e Y) d, by
      induction l generalizing d with
      | nil => exact component_mem _ _
      | cons i l ih => exact normalize_mem_degreePart i 1 ih d⟩

/-- A factor in front stays in front when copies of `ν` are joined to the strands. -/
theorem withNu_mul (l : List (Fin m))
    (N Y : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval))) :
    withNu l (N * Y) = N * withNu l Y := by
  refine GradedCompletion.ext fun d => ?_
  rw [withNu, component_mk, component_mul]
  simp only [withNu, component_mk]
  induction l generalizing d with
  | nil => exact component_mul ..
  | cons i l ih =>
    simp only [List.foldr_cons]
    generalize l.foldr (fun i y => normalize i 1 y) (fun e => component _ e Y) = z at ih ⊢
    have h1 : l.foldr (fun i y => normalize i 1 y) (fun e => component _ e (N * Y)) =
        fun d => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal d, component _ q.1 N * z q.2 := funext ih
    rw [h1]
    simp only [Kontsevich.stringLinkIntegral.normalize, map_sum, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
      (fun x _ => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, c, e⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨a, b⟩, c, e⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨a, b⟩, c, e⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
      omega
    · rintro ⟨⟨a, b⟩, c, e⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
      omega
    · rintro ⟨⟨a, b⟩, c, e⟩ h
      exact mul_connSum i _ _ _

/-- The series `Z(T)` of a framed string link with a copy of `ν` on every strand. -/
def strandSeries (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval)) :=
  withNu (List.finRange m) (stringLinkIntegral T w)

/-- The series `Ž(T)` has the parallels of `ν` as a further factor. -/
theorem checkedStringLinkIntegral_eq (T : TangleB m 0) (w : Fin m → ℤ) :
    checkedStringLinkIntegral T w = parallelNu m * strandSeries T w :=
  withNu_mul _ _ _

/-- The integrand: the series carried to open diagrams by the inverse of the symmetrisation. -/
def integrand (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion (degreePart ℂ (colourKinds m)) :=
  GradedCompletion.mk _ fun d =>
    ⟨(pbwEquiv m).symm (component _ d (strandSeries T w)),
      pbwEquiv_symm_mem_degreePart (component_mem _ _)⟩

/-- The formal Gaussian integral of the integrand of a string link that closes to `L`. -/
def preIntegral (T : TangleB m 0) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    Space.Completed ℂ :=
  gaussianIntegral (matrixOf L) (integrand T L.framing)

/-- The same for the unknot with framing `ε`. -/
def unknotIntegral (ε : ℤ) : Space.Completed ℂ :=
  gaussianIntegral (Matrix.of fun _ _ => (ε : ℂ)) (integrand straightStrand fun _ => ε)

/-- The normalised integral, with one copy of `ν` on every strand. -/
def integral (T : TangleB m 0) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    Space.Completed ℂ :=
  Ring.inverse (unknotIntegral 1) ^
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
    Ring.inverse (unknotIntegral (-1)) ^
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
    preIntegral T L

/-- The series `z` is a value of the integral of the manifold `M`: it is computed from a framed link
with invertible linking matrix, surgery on which gives `M`, and a string link closing to it. -/
def IsValue (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : TangleB m 0),
    (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 ∧
      Kirby.IsSurgery L.toSphere M.carrier M.orientation ∧
        T.IsMorse ∧ T.ClosesTo L.toLink ∧ z = integral T L

/-- The integrand begins with `1`. -/
theorem component_zero_integrand (T : TangleB m 0) (w : Fin m → ℤ) :
    component _ 0 (integrand T w) = 1 := by
  have hl : ∀ (l : List (Fin m)) (f : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)),
      l.foldr (fun i y => normalize i 1 y) f 0 = f 0 := fun l f => by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, normalize_apply_zero, ih]
  rw [integrand, component_mk]
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (pbwEquiv_one m).symm)
  rw [strandSeries, withNu, component_mk]
  refine (hl _ _).trans ?_
  rw [component_apply]
  exact (PowerSeries.coeff_mk _ _).trans (term_zero T w)

/-- A formal Gaussian integral of a series that begins with `1` is a unit. -/
theorem isUnit_gaussianIntegral {Λ : Matrix (Colour m) (Colour m) ℂ}
    {G : GradedCompletion (degreePart ℂ (colourKinds m))} (hG : component _ 0 G = 1) :
    IsUnit (gaussianIntegral Λ G) := by
  refine isUnit_of_component_zero_eq_one _ ?_
  have hP : component _ 0 (gaussianPerturbation Λ G) = 1 := by
    rw [gaussianPerturbation, component_zero_mul, hG, mul_one]
    exact component_zero_exp _
  rw [component_apply]
  unfold gaussianIntegral
  rw [PowerSeries.coeff_mk]
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, hP, strutPairing_one_eq]
  exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)

/-- The integrand of a Morse string link is Gaussian with the linking matrix of the link to which
it closes. -/
theorem isGaussian_integrand {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) : IsGaussian (matrixOf L) (integrand T L.framing) := by
  obtain ⟨p, hp⟩ := hTL.1
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  have hmat : matrixOf (⟨D, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) = matrixOf L := by
    unfold matrixOf
    rw [linkingMatrix_eq_of_isotopicB hD]
  have hoff : ∀ i j, i ≠ j → matrixOf L i j =
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) i j (unframedTerm T 1) := fun i j hij => by
    rw [← chordCount_unframedTerm_one hp hT L.framing hij,
      chordCount_checkedStringLinkIntegral_one (L := ⟨D, L.framing⟩) hDm
        (isReducedClosure_of_closesTo hT (closesTo_of_isotopicB hTL hD)) hij, ← hmat]
    rfl
  have hsymm : (matrixOf L).IsSymm := Matrix.IsSymm.ext fun i j => by
    by_cases hij : i = j
    · rw [hij]
    · rw [hoff i j hij, hoff j i (Ne.symm hij), chordCount, chordCount,
        show chordFeet i j = chordFeet j i from funext fun s => Nat.add_comm _ _]
  refine isGaussian_of_removeChord hsymm fun a b d => ?_
  rw [integrand, component_mk, component_mk, removeChord_pbwEquiv_symm, ← map_smul]
  refine congrArg (pbwEquiv m).symm ?_
  rw [strandSeries, withNu, component_mk, component_mk]
  have hZ : (fun e => component _ e (stringLinkIntegral T L.framing)) = term T L.framing :=
    funext fun e => PowerSeries.coeff_mk _ _
  have hfold : ∀ l : List (Fin m),
      removeChord (intervals_ne_circledAsterisk m) a b
          (l.foldr (fun i y => normalize i 1 y) (term T L.framing) 0) = 0 ∧
        ∀ e, removeChord (intervals_ne_circledAsterisk m) a b
            (l.foldr (fun i y => normalize i 1 y) (term T L.framing) (e + 1)) =
          strutScalar (matrixOf L) a b •
            l.foldr (fun i y => normalize i 1 y) (term T L.framing) e := by
    intro l
    induction l with
    | nil =>
      exact removeChord_term hp hT L.framing
        (fun i => congrArg Int.cast (Knot.Link.linkingMatrix_apply_self _ _ i)) hoff a b
    | cons i l ih => exact removeChord_normalize i 1 ih.1 ih.2
  have h := (hfold (List.finRange m)).2 d
  rw [← hZ] at h
  exact h

/-- **The parallels of `ν` shift the term of degree one** of the integral of a link with two
components by the sum of the entries of the inverse linking matrix. -/
theorem component_one_preIntegral {T : TangleB 2 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) :
    component (Space.degreePart ℂ) 1 (Aarhus.preIntegral T L) =
      component (Space.degreePart ℂ) 1 (preIntegral T L) +
        (-(∑ i, ∑ j, (matrixOf L)⁻¹ i j) / 48) • Diagram.theta.cls ℂ := by
  have hG := isGaussian_integrand hT hTL
  have hN : ∀ d, component _ d (parallelNu 2) =
      parallelStrands ℂ 2 (lineSymmetrization ℂ (component _ d (wheelsElement ℂ))) := fun d => by
    rw [parallelNu, component_mk]
    exact congrArg (parallelStrands ℂ 2) (lineNu_eq d)
  have h0 : component _ 0 (gaussianPerturbation (matrixOf L) (integrand T L.framing)) = 1 := by
    rw [gaussianPerturbation, component_zero_mul, component_zero_integrand, mul_one]
    exact component_zero_exp _
  have h := component_one_gaussianIntegral_mul (k := ℂ) (m := 2) (Λ := matrixOf L)
    (G := integrand T L.framing) (G' := symmetrizedIntegral T L.framing)
    (Y := strandSeries T L.framing) (N := parallelNu 2)
    (fun d => by
      rw [integrand, component_mk]
      exact (pbwEquiv 2).apply_symm_apply _)
    (fun d => by
      rw [← checkedStringLinkIntegral_eq, symmetrizedIntegral, component_mk]
      exact (pbwEquiv 2).apply_symm_apply _)
    (UnitIntegral.component_zero_parallelNu 2)
    (fun d hd => by
      rw [hN]
      rcases d with _ | _ | d
      · exact absurd rfl hd
      · rw [component_one_wheelsElement, map_zero, map_zero]
        exact Submodule.zero_mem _
      · exact parallelStrands_mem_strandVertexSpan (by omega)
          (component_wheelsElement_mem_balancedPart ℂ _))
    h0 hG (isGaussian_of_closesTo isReducedClosure_of_closesTo hT hTL)
  refine h.trans (congrArg _ ?_)
  have hterm : ∀ d, vertexTerm 2 ((strandEquiv ℂ 2).symm (component _ d (parallelNu 2))) =
      if d = 2 then doubledColours ℂ (component _ 2 (wheelsElement ℂ)) else 0 := fun d => by
    have e : (strandEquiv ℂ 2).symm (component _ d (parallelNu 2)) =
        doubledColours ℂ (component _ d (wheelsElement ℂ)) := by
      rw [LinearEquiv.symm_apply_eq, hN]
      exact parallelStrands_symmetrizationAt _
    rw [e, vertexTerm_doubledColours (component_wheelsElement_mem_balancedPart ℂ d)]
    split_ifs with hd
    · rw [hd]
    · rfl
  refine (Finset.sum_eq_single 1 (fun d _ hd => by rw [hterm, if_neg (by omega), map_zero])
    (fun h => absurd (Finset.mem_range.2 (by norm_num)) h)).trans ?_
  rw [hterm, if_pos rfl]
  exact strutPairing_doubledColours_wheels _ hG.1.inv

/-- The Hopf link with framings zero and one component reversed. -/
def reversedHopfLink : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨hopfLinkZero.toLink.reorient ![true, false], hopfLinkZero.framing⟩

/-- Reversing one component changes the sign of the linking number. -/
theorem linkingMatrix_reversedHopfLink :
    reversedHopfLink.toSphere.toLink.linkingMatrix reversedHopfLink.framing =
      !![0, -1; -1, 0] := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Knot.Link.linkingMatrix_apply_self]
    fin_cases i <;> rfl
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
    change (hopfLink.reorient ![true, false]).toSphere.sphereLinkingNumber i j = _
    rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_reorient_of_ne]
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp [linkingNumber_hopfLink, Knot.Link.linkingNumber_symm]
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | decide

/-- As framed links without orientations the two are the same. -/
theorem isotopicB_reversedHopfLink :
    hopfLinkZero.toSphere.IsotopicB reversedHopfLink.toSphere :=
  ⟨Equiv.refl _, ![true, false], Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl),
    fun _ => rfl⟩

/-- The linking matrices of the two Hopf links are invertible. -/
theorem det_linkingMatrix_ne_zero :
    (hopfLinkZero.toSphere.toLink.linkingMatrix hopfLinkZero.framing).det ≠ 0 ∧
      (reversedHopfLink.toSphere.toLink.linkingMatrix reversedHopfLink.framing).det ≠ 0 := by
  rw [linkingMatrix_hopfLinkZero, linkingMatrix_reversedHopfLink, Matrix.det_fin_two_of,
    Matrix.det_fin_two_of]
  norm_num

/-- **With one copy of `ν` on every strand alone the Århus integral depends on the orientations of
the components**: it tells the Hopf link with framings zero from the same link with one component
reversed, whichever string links close to them. -/
theorem integral_hopfLink_ne {T T' : TangleB 2 0} (hT : T.IsMorse)
    (hTL : T.ClosesTo hopfLinkZero.toLink) (hT' : T'.IsMorse)
    (hTL' : T'.ClosesTo reversedHopfLink.toLink) :
    integral T hopfLinkZero ≠ integral T' reversedHopfLink := by
  intro h
  have hright := integral_invariant_proved.2.2.2.2.1 2 2 hopfLinkZero reversedHopfLink T T'
    det_linkingMatrix_ne_zero.1 det_linkingMatrix_ne_zero.2 hT hTL hT' hTL'
    (Relation.EqvGen.rel _ _ (Or.inl isotopicB_reversedHopfLink))
  have hpos := isotopicB_reversedHopfLink.posInertia_linkingMatrix_eq
  have hneg := isotopicB_reversedHopfLink.negInertia_linkingMatrix_eq
  have hu : ∀ ε, IsUnit (unknotIntegral ε) := fun ε =>
    isUnit_gaussianIntegral (component_zero_integrand _ _)
  have e : preIntegral T hopfLinkZero = preIntegral T' reversedHopfLink := by
    refine ((((hu 1).ringInverse.pow _).mul
      ((hu (-1)).ringInverse.pow _)).mul_right_inj).1 (h.trans ?_)
    unfold integral
    exact congrArg₂ (fun a b => Ring.inverse (unknotIntegral 1) ^ a *
      Ring.inverse (unknotIntegral (-1)) ^ b * preIntegral T' reversedHopfLink) hpos hneg
  have e' : Aarhus.preIntegral T hopfLinkZero = Aarhus.preIntegral T' reversedHopfLink := by
    refine ((((isUnit_unknotIntegral 1).ringInverse.pow _).mul
      ((isUnit_unknotIntegral (-1)).ringInverse.pow _)).mul_right_inj).1 (hright.trans ?_)
    unfold Aarhus.integral
    exact congrArg₂ (fun a b => Ring.inverse (Aarhus.unknotIntegral 1) ^ a *
      Ring.inverse (Aarhus.unknotIntegral (-1)) ^ b * Aarhus.preIntegral T' reversedHopfLink)
        hpos hneg
  have h1 := component_one_preIntegral hT hTL
  rw [e, e', component_one_preIntegral hT' hTL', add_right_inj] at h1
  have hi : (matrixOf hopfLinkZero)⁻¹ = !![0, 1; 1, 0] := by
    have hm : matrixOf hopfLinkZero = !![0, 1; 1, 0] := by
      unfold matrixOf
      rw [linkingMatrix_hopfLinkZero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hm]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hi' : (matrixOf reversedHopfLink)⁻¹ = !![0, -1; -1, 0] := by
    have hm : matrixOf reversedHopfLink = !![0, -1; -1, 0] := by
      unfold matrixOf
      rw [linkingMatrix_reversedHopfLink]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hm]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h2 := sub_eq_zero.2 h1
  rw [hi, hi', ← sub_smul] at h2
  refine smul_ne_zero ?_ (cls_theta_ne_zero ℂ) h2
  simp only [Fin.sum_univ_two]
  simp
  norm_num

/-- **With one copy of `ν` on every strand alone the Århus integral is no invariant of rational
homology spheres**: the three-sphere, which is surgery on the Hopf link with framings zero, has two
values. -/
theorem not_forall_isValue_eq :
    ¬ ∀ (M : BordismB.ClosedOrientedManifold 3) (z z' : Space.Completed ℂ),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → IsValue M z → IsValue M z' → z = z' := by
  intro h
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo hopfLinkZero.toLink
  obtain ⟨T', hT', hTL'⟩ := TangleB.exists_isMorse_closesTo reversedHopfLink.toLink
  refine integral_hopfLink_ne hT hTL hT' hTL' (h S _ _ ?_
    ⟨2, hopfLinkZero, T, det_linkingMatrix_ne_zero.1, isSurgery_hopfLink_zero, hT, hTL, rfl⟩
    ⟨2, reversedHopfLink, T', det_linkingMatrix_ne_zero.2,
      isSurgery_hopfLink_zero.of_isotopicB isotopicB_reversedHopfLink, hT', hTL', rfl⟩)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  change Manifold3.IsRationalHomologySphere (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv
    Finite.of_subsingleton⟩

end Checks.PrintedNormalisation

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
