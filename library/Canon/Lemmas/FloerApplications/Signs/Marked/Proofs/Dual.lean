/-
Lemmas only: interchanging the families of circles keeps the groups of the levels.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Count
import Canon.Lemmas.FloerApplications.Signs.Dual.Transpose
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Dispatch
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerPair
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Slide
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange

/-!
# Interchanged families and the groups of the levels

For the reversed path a system of the interchanged diagram turns into one of the diagram whose
signed counts are the transposed ones up to signs of the sources.  As the counts square to zero,
the groups of the levels are the same, the levels having the opposite signs.  So marked diagrams
whose interchanged diagrams have the same groups have the same groups themselves.

## Main results

* `FarFloer.Signs.exists_turned_lineGroup_addEquiv`: one diagram.
* `FarFloer.Signs.hasSameLineGroups_of_dual`: two diagrams.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- A class is blocked exactly when the turned one is. -/
theorem isBlockedClass_classEquiv_iff {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    IsBlockedClass (Duality.dual D) z ((Duality.dualGenerator D).symm y)
        ((Duality.dualGenerator D).symm x) (Duality.classEquiv φ) ↔
      IsBlockedClass D z x y φ := by
  refine and_congr (forall_congr' fun μ => imp_congr (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ μ) Iff.rfl) (and_congr ?_ ?_)
  · exact forall_congr' fun i => forall_congr' fun n =>
      iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl
  · exact forall₂_congr fun p _ => forall_congr' fun n =>
      iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl

/-- The composite of two of the signed differentials in coordinates. -/
theorem apply_apply_eq_sum {ι : Type*} [Fintype ι] (d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)) (x v : ι) :
    d (d (single x 1)) v = ∑ y, d (single x 1) y * d (single y 1) v := by
  conv_lhs => rw [← univ_sum_single (d (single x 1)), map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_one (d (single x 1) y), ← smul_single', map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_one]

/-- Where the counts on all generators square to zero, so do those on a level. -/
theorem signedDifferential_sq_eq_zero_of_blocked
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hsq : blockedDifferential z o J ∘ₗ blockedDifferential z o J = 0) {L : D.Generator → ℤ}
    (hL : D.IsLevel z L) (b : ℤ) (v : ↥{x | L x = b} →₀ ℤ) :
    o.signedDifferential J (IsBlockedClass D z) {x | L x = b}
      (o.signedDifferential J (IsBlockedClass D z) {x | L x = b} v) = 0 := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have := Fintype.ofFinite ↥{x | L x = b}
  set δ := o.signedDifferential J (IsBlockedClass D z) {x | L x = b}
  have hδ : ∀ x y : ↥{x | L x = b},
      δ (single x 1) y = o.signedCount J x y (IsBlockedClass D z x y) := fun x y => by
    simp [δ, CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      Finsupp.finsetSum_apply, single_apply]
  suffices h : δ ∘ₗ δ = 0 from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun w => ?_)
  show δ (δ (single x 1)) w = 0
  have h := DFunLike.congr_fun (LinearMap.congr_fun hsq (single x.1 1)) w.1
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
    apply_apply_eq_sum, blockedDifferential_single_apply] at h
  rw [apply_apply_eq_sum]
  simp only [hδ]
  refine (Finset.sum_subtype (Finset.univ.filter fun y => L y = b) (p := (· ∈ {x | L x = b}))
    (by simp) fun y => o.signedCount J x y (IsBlockedClass D z x y) *
      o.signedCount J y w (IsBlockedClass D z y w)).symm.trans ?_
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_).trans h
  rw [signedCount_eq_zero_of_level_ne o J hL (x := x.1) (y := y)
    (fun he => hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, he.symm.trans x.2⟩)), zero_mul]

/-- **A system turned.**  A system of the interchanged diagram gives one of the diagram with the
same groups for the reversed path, the levels having the opposite signs. -/
theorem exists_turned_lineGroup_addEquiv (A : AnalyticData D)
    (o : CoherentOrientation {K | (Duality.dualData A).IsPath K}
      (torus (range ∘ (Duality.dual D).lower)) (torus (range ∘ (Duality.dual D).upper))) :
    ∃ o' : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)),
      ∀ J, A.IsPath J →
        blockedDifferential (D := Duality.dual D) z o (revPath J) ∘ₗ
            blockedDifferential (D := Duality.dual D) z o (revPath J) = 0 →
        ∀ L : (Duality.dual D).Generator → ℤ, (Duality.dual D).IsLevel z L → ∀ b,
          Nonempty (lineGroup D z o' J (fun x => -L ((Duality.dualGenerator D).symm x)) (-b) ≃+
            lineGroup (Duality.dual D) z o (revPath J) L b) := by
  classical
  let E := Duality.dual D
  obtain ⟨F, hF⟩ := exists_framedTori E.isCurveFamily_lower E.isCurveFamily_upper E.crosses
    E.contMDiff_lower E.contMDiff_upper
  have h' : MapsTo revPath {K | A.IsPath K} {K | (Duality.dualData A).IsPath K} := fun K hK =>
    isNearlySymmetricPathFor_revPath hK
  have h𝒥 : ∀ K ∈ {K | (Duality.dualData A).IsPath K}, IsTamedPath (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) K := fun K hK => isTamedPath_of_isPath hK
  obtain ⟨s, hs⟩ := exists_signs_signedCount_turnedOrientation o hF h𝒥 h'
  refine ⟨turnedOrientation o hF h𝒥 h', fun J hJ hsq L hL b => ?_⟩
  have := E.finite_generator
  have hrev : revPath (revPath J) = J := revPath_revPath J
  let g : ↥{x : D.Generator | -L ((Duality.dualGenerator D).symm x) = -b} ≃ ↥{x | L x = b} :=
    (Duality.dualGenerator D).symm.subtypeEquiv fun x => neg_inj
  have := Fintype.ofFinite ↥{x | L x = b}
  have := Fintype.ofEquiv _ g.symm
  have hent := fun x y : ↥{x | L x = b} =>
    hs (revPath J) (h' hJ) (hrev.symm ▸ hJ) x.1 y.1 (IsBlockedClass E z x y)
      (IsBlockedClass D z (Duality.dualGenerator D y) (Duality.dualGenerator D x))
      fun φ => isBlockedClass_classEquiv_iff (D := E) φ
  refine nonempty_homology_addEquiv_of_transpose g (fun x => s x.1)
    (signedDifferential_sq_eq_zero_of_blocked hsq hL b) (fun x y hne => (hent x y).2 ?_)
    fun x y => ?_
  · simpa [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      Finsupp.finsetSum_apply, single_apply] using hne
  · have h := (hent (g x) (g y)).1
    rw [hrev] at h
    simp only [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      linearCombination_single, one_smul, Finsupp.finsetSum_apply, single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h

/-- The levels of the interchanged diagram, read on the diagram. -/
theorem isLevel_of_dual {L : (Duality.dual D).Generator → ℤ}
    (hL : (Duality.dual D).IsLevel z L) :
    D.IsLevel z fun x => -L ((Duality.dualGenerator D).symm x) :=
  (Duality.isLevel_dual_iff D z _).1 (by simpa using hL)

/-- Two generic properties hold together on the paths of the data. -/
theorem holdsForGenericPath_isPath_and (A : AnalyticData D)
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => A.IsPath J ∧ P J ∧ Q J := by
  obtain ⟨U, hU, hd, h⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Fin 2)
    (P := ![P, Q]) (fun i => by fin_cases i <;> assumption)
  exact ⟨U, hU, hd, fun J hJ => ⟨J.2.1, h J hJ 0, h J hJ 1⟩⟩

/-- **Interchanged families.**  Rigid diagrams whose interchanged diagrams have the same groups of
the levels have the same groups themselves, the counts squaring to zero. -/
theorem hasSameLineGroups_of_dual
    (hsq : ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z → HasBlockedSquareZero D z)
    (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
    (h : HasSameLineGroups ⟨Duality.dual P.1, P.2⟩ ⟨Duality.dual Q.1, Q.2⟩) :
    HasSameLineGroups P Q := by
  intro A A'
  obtain ⟨Good, Good', hG, hG', hiso⟩ := h (Duality.dualData A) (Duality.dualData A')
  refine ⟨_, _, Duality.holdsForGenericPath_reverse
    (holdsForGenericPath_isPath_and _ hG (hsq _ _ (isRigid_dual hP) (Duality.dualData A))),
    holdsForGenericPath_isPath_and A' (Duality.holdsForGenericPath_reverse hG') (hsq _ _ hQ A'),
    fun J J' ⟨hJr, hJ, hJsq⟩ ⟨hJ'p, hJ', hJ'sq⟩ o' L' hL' => ?_⟩
  have hJp : A.IsPath J := by
    have := isNearlySymmetricPathFor_revPath hJr
    exact (congrArg A.IsPath (revPath_revPath J)).mp this
  obtain ⟨od', hod'⟩ := exists_turned_lineGroup_addEquiv (D := Duality.dual Q.1) (z := Q.2)
    (Duality.dualData A') o'
  obtain ⟨od, Ld, κ, hLd, e⟩ := hiso _ _ hJ hJ' od'
    (fun x => -L' ((Duality.dualGenerator (Duality.dual Q.1)).symm x)) (isLevel_of_dual hL')
  obtain ⟨o, ho⟩ := exists_turned_lineGroup_addEquiv (z := P.2) A od
  refine ⟨o, fun x => -Ld ((Duality.dualGenerator P.1).symm x), -κ, isLevel_of_dual hLd,
    fun b => ?_⟩
  have e1 := ho J hJp (hJsq od) Ld hLd (-b + κ)
  have e2 := hod' _ (isNearlySymmetricPathFor_revPath hJ'p)
    ((congrArg (fun K => blockedDifferential Q.2 o' K ∘ₗ blockedDifferential Q.2 o' K = 0)
      (revPath_revPath J')).mpr (hJ'sq o')) L' hL' b
  replace e2 := (congrArg (fun K => Nonempty (_ ≃+ lineGroup Q.1 Q.2 o' K L' b))
    (revPath_revPath J')).mp e2
  rw [show b + -κ = -(-b + κ) by ring]
  exact ⟨(e1.some.trans (e (-b)).some).trans e2.some⟩

end FarFloer.Signs

end
