import Canon.CobordismSingularities.Proofs.Structured.Assembly.CollarLiftStrata
import Canon.CobordismSingularities.Proofs.Structured.Assembly.EncodeProductStrata
import Canon.CobordismSingularities.Proofs.Structured.Assembly.SuspensionStrata
import Canon.CobordismSingularities.Structured.Product
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarLiftsOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeSquare
import Canon.CobordismSingularities.Test.Proofs.Assembly

/-!
# The encoded products with moved fibres are the lifts

A suspended bordism with free boundary is a configuration of the point, and a smoothed frame gives
walls along its frames.  The encoded product of the two has the intervals of the configuration and
the strata that the pair gives with these walls, so it is the configuration under the lift to the
collar families.

## Main results

* `CobordismSingularities.Structured.strata_encodeConfig_productBdry`: the intervals and strata.
* `CobordismSingularities.Structured.encodeConfig_productBdry_eq_collarLift`: it is the lift.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherBord Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismSingularities.Collar (pointShape frontGraph frontTimes topProj topForget
  isClopen_linkedBase isPrincipalBundle_topProj isSimplexWalls_topForget isLinked_iff_topProj
  eq_one_of_smul_frame_eq t2Space_topFrame smoothWalls identifiedStrata pairField classPairMap
  isAdmissible_classPairMap frameIdentification collarLift unlinkedLift
  strata_forgetCollar_collarLift HasRecordedFamilies)
open CobordismSingularities.Structured.Excision (ofShape)
open CobordismSingularities.Test (unlabel isPointLink_halfIntervalEnd bulk_spec uniqueLabelZero
  uniqueLabelOne)

noncomputable section

namespace CobordismSingularities.Structured

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- **The strata of the encoded products.**  An encoded product with moved fibres has the
intervals of the configuration of its suspended bordism and the strata of the pair of this
configuration and the frames, the walls identified by those of the smoothing. -/
theorem strata_encodeConfig_productBdry (hn : n = n - (k + 1) + 1 + k)
    (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (x : ((boundaryDiagram (n - (k + 1)) X.length_eq).obj d).obj c)
    (s : X.smoothFrames.obj c) :
    let τ : StructuredFamily
        (fieldStructure (Excision.configType (ofShape X.toStructuredShape))) _ _ c.unop :=
      (((Excision.encodeConfig X.toStructuredShape X.length_le X.isLink).app d).app c
        ((X.productBdry d).app c (x, s))).1
    let ρ : StructuredFamily
        (fieldStructure (CobordismSingularities.Excision.configType (pointShape n k))) _ _ c.unop :=
      (((suspensionConfig hn X.length_eq).app d).app c x).1
    τ.family.intervals = ρ.family.intervals ∧
      ∀ β, Excision.strata τ β = identifiedStrata
        (pairField (classPairMap (pointShape n k)
          ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) isAdmissible_classPairMap
            (stdRestrict ((topForget X).app c s)) ρ)
        (frameIdentification (stdRestrict ((topForget X).app c s))
          fun t ↦ smoothWalls s.1.2 (stdToExt t)) β := by
  intro τ ρ
  obtain ⟨P, hρ, hI₁, hI₂, hP⟩ :=
    exists_pointTuple_suspensionConfig hn X.length_eq rfl X.length_le d c x
  have := uniqueLabelZero (halfIntervalEnd (n - (k + 1)))
  have := uniqueLabelOne (halfIntervalEnd (n - (k + 1)))
  let p : X.LastBdry d.1 (fun i ↦ d.2.unop i) c.unop.len := x.1.2
  have hp := fun h j b ↦ StructuredSingularityDatum.bdry_empty_of_unitPoint
    (K := fun q ↦ d.2.unop (lastDirection X.length_eq q)) p (x.2 h) j b
  let Q := X.productBdryTuple x.1.1 p hp s
  have hI : P.1.1 = productIntervals X.length_eq x.1.1 p.1.1 := funext fun i ↦ by
    by_cases hi : (i : ℕ) < k
    · rw [hI₁ i hi, productIntervals, dif_pos hi]
    · obtain ⟨q, rfl⟩ := exists_lastDirection_eq X.length_eq hi
      rw [productIntervals_lastDirection]
      exact hI₂ q
  let G₀ := fun β ↦ frontGraph X.length_eq '' (unlabel '' p.1.2 0 β)
  have hG₀ : ∀ j β, P.1.2 j β = Collar.pointGraphs n k (G₀ β) j := fun j β ↦ by
    refine (hP j β).trans (congrArg (Collar.pointGraphs n k · j) (inter_eq_left.2 ?_))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hlast : ∀ t, frontTimes X.length_eq (1 / 2) t = lastTimes n k (1 / 2) t := fun t ↦
      funext fun i ↦ by
        by_cases hi : (i : ℕ) < k <;> simp [frontTimes, lastTimes, hi]
    show ((frontTimes X.length_eq (1 / 2) z.1.1.2.1, z.1.1.2.2) : (Fin n → ℝ) × _) ∈ boxFamily P.1.1
    rw [hlast, hI]
    refine lastTimes_mem_boxFamily X.length_eq (fun h ↦ ?_) p.1.1 (p.subset_box 0 β hz)
    exact (hp h 0 β).subset hz
  refine ⟨?_, fun β ↦ ?_⟩
  · show τ.family.intervals = _
    rw [show ρ = _ from hρ]
    exact congrArg (fun I ↦ ((ParamGrid.ofIntSimplex I).pull _).toIntervalGrid) hI.symm
  · have hspec := bulk_spec (isPointLink_halfIntervalEnd (n - (k + 1))) p.2
    rw [show ρ = _ from hρ]
    refine strata_encode_productBdry (X := X) (α := s.1.1) (S := s.1.2)
      (G := fun β ↦ p.1.2 0 β) (H := fun β ↦ p.1.2 1 β) (GW := G₀)
      (fun _ ↦ rfl) (fun _ ↦ rfl) s.2 P hG₀ Q rfl rfl (fun _ ↦ rfl)
      (fun β ↦ (hspec β).2.2.2) (fun β zN hz h0 ↦ ?_) (WithTopology.toTopology ⊥
        (uniqueLabelOne (halfIntervalEnd (n - (k + 1)))).default) X.length_le β
    obtain ⟨ε, -, hpos, hiff⟩ := (hspec β).2.1
    have hbox := p.subset_box 0 β hz
    exact ((hiff (unlabel zN) hbox (lt_of_eq_of_lt h0 (hpos _ hbox))).1
      (mem_image_of_mem _ hz)).2.1

variable [T2Space (X.bundle (Fin.last k).succ).Base]

/-- **The encoded products are the lifts** of the suspended bordisms as configurations. -/
theorem encodeConfig_productBdry_eq_collarLift (hn : n = n - (k + 1) + 1 + k)
    (hex : HasRecordedFamilies (ofShape X.toStructuredShape)) (d : Local.Index n)
    (c : SimplexCategoryᵒᵖ)
    (x : ((boundaryDiagram (n - (k + 1)) X.length_eq).obj d).obj c)
    (s : X.smoothFrames.obj c) :
    haveI := t2Space_topFrame X
    ((Excision.encodeConfig X.toStructuredShape X.length_le X.isLink).app d).app c
        ((X.productBdry d).app c (x, s)) =
      ((collarLift (topProj X) (isPrincipalBundle_topProj X).map_smul (topForget X)
          (isClopen_linkedBase X) eq_one_of_smul_frame_eq (X.length_le : k + 1 ≤ n) hex
          (isSimplexWalls_topForget X) (isLinked_iff_topProj X)
          (unlinkedLift (X.length_le : k + 1 ≤ n) (topProj X) (topForget X) (isClopen_linkedBase X)
            (isPrincipalBundle_topProj X).map_smul fun f ↦ (isLinked_iff_topProj X f).1) ≫
        Excision.collarToConfig (ofShape X.toStructuredShape)).app d).app c
          (Quot.mk _ (((suspensionConfig hn X.length_eq).app d).app c x, s)) := by
  have := t2Space_topFrame X
  refine Subtype.ext ?_
  obtain ⟨h₁, h₂⟩ := strata_encodeConfig_productBdry X hn d c x s
  obtain ⟨h₃, h₄⟩ := strata_forgetCollar_collarLift eq_one_of_smul_frame_eq (topProj X)
    (isPrincipalBundle_topProj X).map_smul (topForget X) (isClopen_linkedBase X)
    (X.length_le : k + 1 ≤ n) hex (isSimplexWalls_topForget X) (isLinked_iff_topProj X) d c
    (((suspensionConfig hn X.length_eq).app d).app c x) s
  refine eq_of_strata_eq
    (((Excision.encodeConfig X.toStructuredShape X.length_le X.isLink).app d).app c
      ((X.productBdry d).app c (x, s))).2 ?_ (h₁.trans h₃.symm)
    fun β ↦ (h₂ β).trans (h₄ β).symm
  exact ((((collarLift (topProj X) (isPrincipalBundle_topProj X).map_smul (topForget X)
    (isClopen_linkedBase X) eq_one_of_smul_frame_eq (X.length_le : k + 1 ≤ n) hex
    (isSimplexWalls_topForget X) (isLinked_iff_topProj X)
    (unlinkedLift (X.length_le : k + 1 ≤ n) (topProj X) (topForget X) (isClopen_linkedBase X)
      (isPrincipalBundle_topProj X).map_smul fun f ↦ (isLinked_iff_topProj X f).1)).app d).app c
        (Quot.mk _ (((suspensionConfig hn X.length_eq).app d).app c x, s))).2.2)

end CobordismSingularities.Structured
