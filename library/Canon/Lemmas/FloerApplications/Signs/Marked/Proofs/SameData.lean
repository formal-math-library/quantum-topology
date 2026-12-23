/-
Lemmas only: the groups of the levels of a marked diagram do not depend on the analytic data.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Dispatch
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels

/-!
# Two choices of analytic data

A system of orientations for the paths of some data of a pointed diagram is the restriction of
one for all paths tamed for the two tori, and that one restricts to the paths of any other data.
Two choices of data share a regular path, where the two systems sign every disc alike and so give
one group in every level.  Hence a diagram whose groups are the same at all regular paths of one
choice of data has the same groups as itself.

## Main results

* `FarFloer.Signs.exists_tamed_extension_pointed`: one system for all tamed paths.
* `FarFloer.Signs.hasSameLineGroups_self_of_paths`: any two choices of data.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- **Extension.**  A system for the paths of data of a pointed diagram is the restriction of one
for all tamed paths. -/
theorem exists_tamed_extension_pointed {D : PointedDiagram} {A : AnalyticData D}
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) :
    ∃ õ : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      ∀ J, A.IsPath J → ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y) O,
        õ.diskSign J φ O = o.diskSign J φ O := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  have hJi : A.IsPath (complexPath D.d _) := A.toNearlySymmetricData.isPath_complexStructurePath
  have hconst : ∀ (o₁ o₂ : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) (x : D.Generator)
      (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hw : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) x w),
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
      (∃ ε : ℤˣ, HasSignRatio (x := x) (y := x) o₁ o₂ (Quot.mk _ ⟨w, hw⟩) ε) →
        HasSignRatio (x := x) (y := x) o₁ o₂ (Quot.mk _ ⟨w, hw⟩) 1 := by
    intro o₁ o₂ x w hw hwx hε
    rcases Nat.eq_zero_or_pos D.d with hd | hd
    · have : IsEmpty (Fin D.d) := by rw [hd]; infer_instance
      have : Subsingleton (SymmetricProductSpace D.Surface D.d) :=
        SymmetricProductSpace.mk_surjective.subsingleton
      obtain ⟨ε, hε⟩ := hε
      have h := pointedSignRatio_juxtapose o₁ o₂ hε hε
      have hself : juxtapose (Quot.mk _ ⟨w, hw⟩ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) x)
          (Quot.mk _ ⟨w, hw⟩) = Quot.mk _ ⟨w, hw⟩ := by
        obtain ⟨a, ha⟩ := Quot.exists_rep (juxtapose (Quot.mk _ ⟨w, hw⟩ :
          WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) x) (Quot.mk _ ⟨w, hw⟩))
        exact ha.symm.trans (congrArg (Quot.mk _) (Subsingleton.elim _ _))
      rw [hself] at h
      rwa [pointedSignRatio_unique o₁ o₂ hε h, Int.units_mul_self] at hε
    · have := NeZero.mk hd.ne'
      have := compactSpace_symmetricProduct D
      exact hasSignRatio_one_of_const F hJi (fun _ _ _ => rfl) ⟨w, hw, rfl, hwx⟩ hε
  obtain ⟨õ, hõ⟩ := exists_extension (hasFlatCharts_tori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper) hF
    (fun _ hJ => isTamedPath_of_isPath hJ) (fun J₀ h₀ J₁ h₁ => by
      obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
      exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
        (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
        hK0 _ (by norm_num), hK1 _ (by norm_num)⟩) hJi (fun _ _ _ => rfl) hconst o
  exact ⟨õ, fun J hJ x y φ O => diskSign_eq_of_sign_eq hJ (isTamedPath_of_isPath hJ)
    (fun r b hr hb => hõ φ J r b hJ hr hb) O⟩

/-- **Any two choices of data.**  A marked diagram whose groups of the levels are the same at all
regular paths of each choice of data has the same groups as itself. -/
theorem hasSameLineGroups_self_of_paths {P : MarkedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hpath : ∀ (A : AnalyticData P.1)
      (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
        (torus (range ∘ P.1.upper))) (J₀ J₁), A.IsPath J₀ → P.1.IsMinusRegular p J₀ →
      A.IsPath J₁ → P.1.IsMinusRegular p J₁ → ∀ L, P.1.IsLevel P.2 L → ∀ b,
        Nonempty (lineGroup P.1 P.2 o J₀ L b ≃+ lineGroup P.1 P.2 o J₁ L b)) :
    HasSameLineGroups P P := by
  intro A A'
  refine ⟨fun J => A.IsPath J ∧ P.1.IsMinusRegular p J,
    fun J => A'.IsPath J ∧ P.1.IsMinusRegular p J, A.holdsForGenericPath_isMinusRegular hp hp',
    A'.holdsForGenericPath_isMinusRegular hp hp', fun J J' hJ hJ' o' L hL => ?_⟩
  obtain ⟨õ, hõ⟩ := exists_tamed_extension_pointed o'
  set o := restrictPaths õ (𝒥 := {J | A.IsPath J}) fun _ h => isTamedPath_of_isPath h with ho
  refine ⟨o, L, 0, hL, fun b => ?_⟩
  obtain ⟨Jc, hc, hc', hcr⟩ := A.exists_common_path A'
    (Reg := fun J => P.1.IsMinusRegular p J)
    fun A'' _ => by
      obtain ⟨G, hG, hGd, h⟩ := A''.holdsForGenericPath_isMinusRegular hp hp'
      exact ⟨G, hG, hGd, fun J hJ => (h J hJ).2⟩
  have hcount : ∀ x y, o.signedCount Jc x y (IsBlockedClass P.1 P.2 x y) =
      o'.signedCount Jc x y (IsBlockedClass P.1 P.2 x y) := fun x y => by
    have hsign : ∀ φ O, o.diskSign (x := x) (y := y) Jc φ O = o'.diskSign Jc φ O := fun φ O =>
      (diskSign_eq_of_sign_eq (o := õ) (o' := o) (isTamedPath_of_isPath hc) hc
        (fun _ _ _ _ => rfl) O).trans
        (hõ Jc hc' x y φ O)
    simp only [CoherentOrientation.signedCount, hsign]
  have he := nonempty_lineGroup_addEquiv_of_entries (P := P) (Q := P) (o := o) (o' := o')
    (J := Jc) (J' := Jc) hL hL (Equiv.refl _) (fun _ => 1) (κ := 0) (fun _ => (add_zero _).symm)
    (fun x y => by simpa using (hcount x y).symm) b
  rw [add_zero] at he ⊢
  exact ⟨((hpath A o J Jc hJ.1 hJ.2 hc hcr L hL b).some.trans he.some).trans
    (hpath A' o' Jc J' hc' hcr hJ'.1 hJ'.2 L hL b).some⟩

end FarFloer.Signs

end
