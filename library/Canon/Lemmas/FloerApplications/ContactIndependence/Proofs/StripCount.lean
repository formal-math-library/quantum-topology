/-
The signed count of the strips of a regular family is a finite sum of signs.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.PointStrips
import Canon.Lemmas.FloerTheory.Naturality.ContinuationRegular
import Canon.Lemmas.FloerTheory.OrientationTransport.StripSign
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Finiteness
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Models.StatementNotions.SignedPerturbation.ConstantStrips

/-!
# The signed count of strips as a sum of signs

A strip of index zero of a regular family has exactly one sign.  On an admissible diagram finitely
many of these strips miss the basepoint, and their signed count is the sum of the signs.  So modulo
two it is the count without signs.

## Main results

* `FarFloer.ContactIndependence.exists_hasStripSign_iff`: **the sign** of a strip.
* `FarFloer.ContactIndependence.signedStripCount_eq_sum`: **the signed count** as a sum.
* `FarFloer.ContactIndependence.intCast_signedStripCount`: the count modulo two.
-/

open scoped Manifold ContDiff ENNReal
open FloerAnalysis FloerAnalysis.Continuation HeegaardFloer Metric Set
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FarFloer.ContactIndependence

/-- A sum over disjoint sets, of which finitely many elements count, is the sum over these. -/
theorem finsum_ite_eq_sum {C V : Type*} {P : C → Prop} [DecidablePred P] {M : C → Set V}
    (hM : ∀ φ ψ v, v ∈ M φ → v ∈ M ψ → φ = ψ) {w : C → V → ℤ} {σ : V → ℤ}
    (hσ : ∀ φ, P φ → ∀ v ∈ M φ, w φ v = σ v) {N : Finset V}
    (hN : ∀ v, v ∈ N ↔ ∃ φ, P φ ∧ v ∈ M φ) :
    (∑ᶠ φ, if P φ then ∑ᶠ v ∈ M φ, w φ v else 0) = ∑ v ∈ N, σ v := by
  classical
  have hI : {φ | P φ ∧ (M φ).Nonempty}.Finite :=
    (N.finite_toSet.biUnion fun v _ => (show {φ | v ∈ M φ}.Subsingleton from
      fun φ h ψ h' => hM φ ψ v h h').finite).subset fun φ ⟨hφ, v, hv⟩ =>
        mem_biUnion ((hN v).2 ⟨φ, hφ, hv⟩) hv
  have hU : (N : Set V) = ⋃ φ ∈ {φ | P φ ∧ (M φ).Nonempty}, M φ := by
    ext v
    simp only [mem_iUnion, exists_prop]
    exact (hN v).trans ⟨fun ⟨φ, hφ, hv⟩ => ⟨φ, ⟨hφ, v, hv⟩, hv⟩, fun ⟨φ, hφ, hv⟩ => ⟨φ, hφ.1, hv⟩⟩
  rw [← finsum_mem_coe_finset, hU, finsum_mem_biUnion
    (fun φ _ ψ _ h => disjoint_left.2 fun v hv hv' => h (hM φ ψ v hv hv')) hI
    fun φ hφ => N.finite_toSet.subset fun v hv => (hN v).2 ⟨φ, hφ.1, hv⟩]
  refine finsum_congr fun φ => ?_
  by_cases hφ : P φ
  · rw [if_pos hφ, finsum_mem_congr rfl (hσ φ hφ)]
    rcases (M φ).eq_empty_or_nonempty with h | h
    · simp [h]
    · exact (finsum_eq_if.trans (if_pos ⟨hφ, h⟩)).symm
  · rw [if_neg hφ]
    exact (finsum_eq_if.trans (if_neg fun h => hφ h.1)).symm

/-- On the symmetric product of no points every strip has the sign one. -/
theorem hasStripSign_iff_eq_one {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) {Tα Tβ : Set (SymmetricProductSpace S d)}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 Tα Tβ)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ} {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ x.1 y.1} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x.1 y.1 φ) (ε : ℤ) :
    HasStripSign o J K T φ u ε ↔ ε = 1 := by
  subst hd
  exact PointStrips.hasStripSign_point_iff o hJ K T u hu ε

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {om : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram om}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}
  (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
    J J' T K)
include hK

/-- The paths of a family, completed off the strip, join its two ends. -/
theorem familyPaths_isPathJoining :
    IsPathJoining (familyPaths K J) J (familyPaths K J (|T| + 1)) (|T| + 1) where
  isPath t := (StatementNotions.ConstantStrips.isPath_familyPaths hK t).1
  eq_bot t ht := funext fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact (if_pos hs).trans ((hK.2 s hs t).2.1 (by linarith [le_abs_self T]))
    · exact if_neg hs
  eq_top := (isTamedJoining_familyPaths hK).eq_top
  contDiffOn := (isTamedJoining_familyPaths hK).contDiffOn

/-- The strips of the family are the solutions for these paths. -/
theorem discs_familyPaths {x y : D.SymProduct}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) :
    discs (familyPaths K J) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y φ =
      continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x y φ := by
  ext u
  refine and_congr (iff_of_true (familyPaths_isPathJoining hK).isAlmostComplexFamily hK.1)
    (exists_congr fun _ => and_congr_right' (and_congr_right' (forall₂_congr fun z hz => ?_)))
  simp only [familyPaths, if_pos (MultiplicityPositive.stripCoordinate_mem_Icc hz)]

/-- **The sign of a strip**: a strip of index zero of a transverse family has exactly one sign, and
this is `1` or `-1`. -/
theorem exists_hasStripSign_iff (o : D.Orientations)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (htr : IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) :
    ∃ σ : ℤˣ, ∀ ε, HasStripSign o J K T φ u ε ↔ ε = σ := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · exact ⟨1, hasStripSign_iff_eq_one hd o hJ hu⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h := familyPaths_isPathJoining hK
  have hP : ∀ t, (data D hd).IsPath (familyPaths K J t) :=
    StatementNotions.ConstantStrips.isPath_familyPaths hK
  have hS : IsStraightJoining (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd))
      (familyPaths K J) (|T| + 1) :=
    { toIsTamedJoining := isTamedJoining_familyPaths hK
      straightα := fun t _ hz =>
        TorusChart.exists_straightening_lower (data D hd).toNearlySymmetricData (hP t) hz
      straightβ := fun t _ hz =>
        TorusChart.exists_straightening_upper (data D hd).toNearlySymmetricData (hP t) hz }
  have hop := fun r : StripRep (D.genus + 1 - 1) D.SymProduct => familyOperator_familyPaths r K J
  -- the linearisations along the family and along its paths are the same
  have hlin : ∀ r : StripRep (D.genus + 1 - 1) D.SymProduct,
      IsFamilyLinearization r (fun s t => familyPaths K J t s) ↔ IsFamilyLinearization r K :=
    fun r => forall₂_congr fun ξ _ => forall₂_congr fun q hq => by
      rw [hop]
      simp only [familyPaths, if_pos (Ioo_subset_Icc_self hq.1), pathInChart]
  have htr' : IsTransverseStripFamily (fun s t => familyPaths K J t s) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) := fun x hx y hy φ u hu => by
    obtain ⟨r, hr, hm, hl, hs⟩ := htr x hx y hy φ u ((discs_familyPaths hK φ).le hu)
    exact ⟨r, hr, hm, (hlin r).2 hl, (hop r).symm ▸ hs⟩
  have hu' := (discs_familyPaths hK φ).ge hu
  -- in index zero the linearised equation is bijective
  have hm := FloerTheory.ContinuationEdge.isRegularMember_of_isTransverseStripFamily (p := 3)
    (data D hd) hp hp' h hP hS htr' x y hu'
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hm
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds (data D hd) h hP hu'
  have hf := isDecayingSection_rep hc hsm hends hξ
  have hbij := bijective_fderiv_equation_of_isRegularMember h hP hp hp' hu' hm
    (fun _ _ _ _ _ _ hc _ hξ hs =>
      (finrank_ker_of_surjective h hP hp hp' hu' hc hξ hs hφ).imp id Nat.cast_eq_zero.1) hc hξ
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori_of_analyticDiagram D
  have hr := FarFloer.Signs.isMemberRep_chartMember (τ := 0) hS hc hu' hf (by
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  have hb := hS.isFraming_memberRep_noBorder hp hp' hF hc hu'.2.choose hf (fun q hq => hξ.2 q hq)
    hbij
  rw [← Orientation.familyOperator_eq_fieldOperator, hop] at hb
  simp only [add_zero] at hr
  obtain ⟨⟨ε, hε, huniq⟩, hone⟩ := FloerTheory.OrientationTransport.existsUnique_hasStripSign (o := o)
    hK hJ hu hr.isOver (fun q hq => by
      rw [hr.map_eq q hq, add_zero, Transverse.diskExtension_stripPoint])
    ((hlin _).1 (by simpa using hr.linearization))
    ((Orientation.eq_noBorder rfl rfl : emptyBorder _ = Orientation.noBorder _) ▸ hb)
  obtain ⟨σ, rfl⟩ : ∃ σ : ℤˣ, ε = σ := by
    rcases hone ε hε with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  exact ⟨σ, fun ε => ⟨huniq ε, fun e => e ▸ hε⟩⟩

/-- **The signed count of finitely many strips** is the sum of their signs.  For a transverse family
let finitely many strips of index zero have the multiplicity `n` at the basepoint.  Then each of
them has exactly one sign, and their signed count is the sum of these signs. -/
theorem signedStripCount_eq_sum_of_finite (o : D.Orientations)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (htr : IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {x y : D.Generator} {n : ℤ} (hfin : {u | ∃ φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1,
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        φ μ ↔ μ = 0) ∧
      (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint φ m ↔ m = n) ∧
      u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ}.Finite) :
    ∃ σ : C(closedBall (0 : ℂ) 1, D.SymProduct) → ℤˣ,
      (∀ u ∈ hfin.toFinset, ∀ φ, u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ →
        ∀ ε, HasStripSign o J K T φ u ε ↔ ε = σ u) ∧
      signedStripCount D.basepoint o J K T x y n = ∑ u ∈ hfin.toFinset, (σ u : ℤ) := by
  classical
  set L := fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =>
    continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ
  set P := fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =>
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      φ μ ↔ μ = 0) ∧
    ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ m ↔ m = n
  have hL : ∀ φ ψ u, u ∈ L φ → u ∈ L ψ → φ = ψ := fun φ ψ u ⟨_, _, h, _⟩ ⟨_, _, h', _⟩ =>
    h.symm.trans h'
  have hσ : ∀ u, ∃ σ : ℤˣ, ∀ φ, P φ → u ∈ L φ → ∀ ε, HasStripSign o J K T φ u ε ↔ ε = σ := by
    intro u
    by_cases h : ∃ φ, P φ ∧ u ∈ L φ
    · obtain ⟨φ, hφ, hu⟩ := h
      obtain ⟨σ, hσ⟩ := exists_hasStripSign_iff hK o hJ htr ((hφ.1 0).2 rfl) hu
      exact ⟨σ, fun ψ _ hu' => hL φ ψ u hu hu' ▸ hσ⟩
    · exact ⟨1, fun φ hφ hu => absurd ⟨φ, hφ, hu⟩ h⟩
  choose σ hσ using hσ
  have hN : ∀ u, u ∈ hfin.toFinset ↔ ∃ φ, P φ ∧ u ∈ L φ := fun u =>
    hfin.mem_toFinset.trans (exists_congr fun φ => and_assoc.symm)
  refine ⟨σ, fun u hu φ hφ => ?_, finsum_ite_eq_sum hL (fun φ hφ u hu => ?_) hN⟩
  · obtain ⟨ψ, hψ, hu⟩ := (hN u).1 hu
    exact hL ψ φ u hu hφ ▸ hσ u ψ hψ hu
  · exact (finsum_mem_congr (show {ε : ℤ | HasStripSign o J K T φ u ε} = {(σ u : ℤ)} from
      ext (hσ u φ hφ hu)) fun _ _ => rfl).trans finsum_mem_singleton

omit hK in
/-- A sum of signs of the strips of one multiplicity is modulo two their number. -/
theorem intCast_eq_continuationCount {x y : D.Generator} {n c : ℤ}
    {N : Finset C(closedBall (0 : ℂ) 1, D.SymProduct)}
    {σ : C(closedBall (0 : ℂ) 1, D.SymProduct) → ℤˣ}
    (hN : ∀ u, u ∈ N ↔ ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1,
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        φ μ ↔ μ = 0) ∧
      (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint φ m ↔ m = n) ∧
      u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ) (h : c = ∑ u ∈ N, (σ u : ℤ)) :
    (c : ZMod 2) =
      continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1 y.1 n := by
  rw [h, Int.cast_sum, Finset.sum_congr rfl fun u _ => show ((σ u : ℤ) : ZMod 2) = 1 by
      rcases Int.units_eq_one_or (σ u) with e | e <;> rw [e] <;> decide,
    Finset.sum_const, nsmul_one, continuationCount, ← ncard_coe_finset]
  exact congrArg (fun S : Set C(closedBall (0 : ℂ) 1, D.SymProduct) => (S.ncard : ZMod 2)) (ext hN)

/-- **The signed count of strips is a sum of signs**: for a regular family on an admissible diagram
finitely many strips of index zero miss the basepoint, each of them has exactly one sign, and the
signed count is the sum of these signs. -/
theorem signedStripCount_eq_sum (hadm : D.IsAdmissible) (o : D.Orientations)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) (x y : D.Generator) :
    ∃ (N : Finset C(closedBall (0 : ℂ) 1, D.SymProduct))
      (σ : C(closedBall (0 : ℂ) 1, D.SymProduct) → ℤˣ),
      (∀ u, u ∈ N ↔ ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ m ↔ m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ) ∧
      (∀ u ∈ N, ∀ φ, u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ →
        ∀ ε, HasStripSign o J K T φ u ε ↔ ε = σ u) ∧
      signedStripCount D.basepoint o J K T x y 0 = ∑ u ∈ N, (σ u : ℤ) := by
  suffices hfin : {u | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1, (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) φ μ ↔ μ = 0) ∧ (∀ m, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ m ↔ m = 0) ∧
      u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ}.Finite by
    obtain ⟨σ, hσ⟩ := signedStripCount_eq_sum_of_finite hK o hJ hR.1 hfin
    exact ⟨hfin.toFinset, σ, fun u => hfin.mem_toFinset, hσ⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Subsingleton (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) := by
      rw [hd]
      infer_instance
    have : Subsingleton C(closedBall (0 : ℂ) 1, D.SymProduct) :=
      ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
    exact toFinite _
  · refine ((finite_classes_of_isAdmissible (A := data D hd) (familyPaths_isPathJoining hK)
      (StatementNotions.ConstantStrips.isPath_familyPaths hK)
      (AnalyticBridge.isAdmissible_pointed D hd hadm) x y).biUnion (t := fun φ =>
        {u | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
          u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ}) fun φ _ => ?_).subset ?_
    · by_cases h : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0
      · exact (hR.2 x.1 x.2 y.1 y.2 φ h).subset fun u hu => hu.2
      · exact finite_empty.subset fun u hu => h hu.1
    · rintro u ⟨φ, hμ, hm, hu⟩
      exact mem_biUnion ⟨fun _ => hm, u, (discs_familyPaths hK φ).ge hu⟩ ⟨(hμ 0).2 rfl, hu⟩

/-- **The signed count modulo two** is the count without signs, for a regular family on an
admissible diagram. -/
theorem intCast_signedStripCount (hadm : D.IsAdmissible) (o : D.Orientations)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) (x y : D.Generator) :
    (signedStripCount D.basepoint o J K T x y 0 : ZMod 2) =
      continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1 y.1 0 := by
  obtain ⟨N, σ, hN, -, h⟩ := signedStripCount_eq_sum hK hadm o hJ hR x y
  exact intCast_eq_continuationCount hN h

end Diagram

end FarFloer.ContactIndependence

end
