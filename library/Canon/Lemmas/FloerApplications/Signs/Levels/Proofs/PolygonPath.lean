/-
Lemmas only: the groups of the levels of a nice diagram at the complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.BigonUnit
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.BlockedCounts
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SameData
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.LocalSigns
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# The complex structure as a path for a nice diagram

In a rigid nice diagram a blocked class with a disc has an empty bigon or square as domain, the
blocked classes between two generators have one domain, and at the complex structure they have at
most one orbit of discs, which is regular (Sarkar and Wang, Theorem 3.3).  This persists with the
signs at nearby paths, so every regular path gives the groups of the levels that are read from the
polygons at the complex structure itself.

## Main results

* `FarFloer.Signs.exists_polygon_of_isBlockedClass`: a blocked class with a disc has a polygon.
* `FarFloer.Signs.exists_unique_class_of_polygon`: one blocked class carries the orbit.
* `FarFloer.Signs.isRegularDisc_complexStructurePath`: the discs at the complex structure.
* `FarFloer.Signs.nonempty_lineGroup_addEquiv_complexStructurePath`: the groups of the levels.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- A blocked class with a disc of a path of the data of a nice diagram has an empty bigon or
square as domain. -/
theorem exists_polygon_of_isBlockedClass (A : AnalyticData D) (hn : IsNiceForW D)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hb : IsBlockedClass D z x y φ)
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : A.IsPath K) {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) :
    ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) := by
  obtain ⟨u, hu, -⟩ := hO
  obtain ⟨F, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hK.2.1 hu
  exact ⟨f, hf, Cells.isEmptyPolygon_of_index_one hn hf hpos
    ((hf.isWFree_iff fun m => D.w_notMem m).1 hb.isWFree_and_index.1)
    ((existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).2.2 1 f
      hb.isWFree_and_index.2 hf)⟩

/-- On a rigid diagram the blocked classes between the ends of one have its domains. -/
theorem IsBlockedClass.iff_isDomain (hR : IsRigid D z) {x y : D.Generator}
    {φ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hb : IsBlockedClass D z x y φ) {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    IsBlockedClass D z x y ψ ↔ IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f :=
  isBlockedClass_iff_isDomain hR hf
    ((hf.isWFree_iff fun m => D.w_notMem m).1 hb.isWFree_and_index.1)
    (fun q hq => ((hf q (hR.vanishes.mem_offCurves hq) 0).1 ((hb.2.2 q hq 0).2 rfl)).symm)
    hb.isWFree_and_index.2

/-- **One class carries the orbit.**  If a blocked class between two generators of a rigid nice
diagram has a polygon as domain, one blocked class between them has a single regular orbit at the
complex structure and a single orbit at nearby paths, and the others have none. -/
theorem exists_unique_class_of_polygon (A : AnalyticData D) (hR : IsRigid D z)
    (hn : IsNiceForW D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hb : IsBlockedClass D z x y φ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hpoly : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) :
    ∃ φ₀ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsBlockedClass D z x y φ₀ ∧
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ₀,
        TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ₀).ncard = 1 ∧
      (∀ ψ, IsBlockedClass D z x y ψ → ψ ≠ φ₀ → unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ = ∅) ∧
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ₀).ncard = 1 ∧
        ∀ ψ, IsBlockedClass D z x y ψ → ψ ≠ φ₀ → unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ = ∅ := by
  set J₀ := complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  set M := fun (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) =>
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ with hM
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hJ₀ : A.IsPath J₀ := A.isPath_complexStructurePath
  have hblocked : ∀ ψ, IsBlockedClass D z x y ψ ↔
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f := fun ψ => hb.iff_isDomain hR hf
  obtain ⟨hone, hreg⟩ :=
    NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp' hindex hpoly
  obtain ⟨O, hO⟩ := Set.ncard_eq_one.1 hone
  obtain ⟨φ₀, hφ₀, hO₀⟩ := mem_iUnion₂.1 (hO.ge (mem_singleton O))
  -- one element in all and one in the class: none in the others
  have hothers : ∀ K, (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1) (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f), M K ψ).ncard = 1 →
      (M K φ₀).Nonempty →
      (M K φ₀).ncard = 1 ∧ ∀ ψ, IsBlockedClass D z x y ψ → ψ ≠ φ₀ → M K ψ = ∅ := by
    intro K h1 hne
    obtain ⟨P, hP⟩ := Set.ncard_eq_one.1 h1
    have hall : ∀ ψ, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f → M K ψ ⊆ {P} :=
      fun ψ hψ Q hQ => hP.le (mem_iUnion₂.2 ⟨ψ, hψ, hQ⟩)
    have h₀ := (subset_singleton_iff_eq.1 (hall φ₀ hφ₀)).resolve_left hne.ne_empty
    refine ⟨by rw [h₀, ncard_singleton], fun ψ hψ hne' => ?_⟩
    refine eq_empty_iff_forall_notMem.2 fun Q hQ => hne' ?_
    obtain rfl : Q = P := hall ψ ((hblocked ψ).1 hψ) hQ
    exact eq_of_mem_unparametrizedModuli hQ (h₀.ge (mem_singleton Q))
  obtain ⟨hcard₀, hempty₀⟩ := hothers J₀ hone ⟨O, hO₀⟩
  refine ⟨φ₀, (hblocked φ₀).2 hφ₀, hreg φ₀ hφ₀, hcard₀, hempty₀, ?_⟩
  -- the disc persists
  obtain ⟨u₀, hu₀, rfl⟩ := hO₀
  have hμ₀ := ((hblocked φ₀).2 hφ₀).isWFree_and_index.2
  have hne : ∃ a b, u₀ a ≠ u₀ b := CPT.not_forall_eq_of_isMaslovIndex_one
    (fun ν hν => (TR.existsUnique_isMaslovIndex φ₀).unique hν hμ₀)
    hu₀.2.choose hu₀.2.choose_spec.1
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj, hfin, -, -⟩ :=
    Persistence.exists_regular_chart A (J₀ := ⟨J₀, hJ₀⟩) hp hp' hindex
      (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2)
      hu₀ hne (hreg φ₀ hφ₀ u₀ hu₀) hμ₀
  classical
  let J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun K => if A.IsPath K then K else J₀
  have hJ' : ∀ K, A.IsPath (J' K) := fun K => by
    simp only [J']
    split_ifs with hK
    exacts [hK, hJ₀]
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  have heq : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, J' K = K := eventually_mem_nhdsWithin.mono fun K hK => if_pos hK
  have ht' : Tendsto J' (𝓝[𝒥] J₀) (𝓝 J₀) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun K hK => hK.symm)
  have hexists := Persistence.eventually_nonempty_inter A (J₀ := ⟨J₀, hJ₀⟩) hp hp' h
    (fun K => (hJ' K).1) ht' hu₀ hξ hsurj (univ_mem : univ ∈ 𝓝 u₀)
  filter_upwards [SuturedNotTaut.eventually_ncard_eq_one_of_below A hf
      ((hf.isWFree_iff fun m => D.w_notMem m).1 hb.isWFree_and_index.1) hb.isWFree_and_index.2
      ((Cells.hasNoFlatDomains_of_isNiceDiagram hn).below f) hpoly, hexists, heq]
    with K hK hne hKe
  refine hothers K hK ?_
  obtain ⟨v, hv, -⟩ := hne
  exact ⟨_, v, hKe ▸ hv, rfl⟩

/-- At the complex structure the blocked discs of a rigid nice diagram are regular. -/
theorem isRegularDisc_complexStructurePath (A : AnalyticData D) (hR : IsRigid D z)
    (hn : IsNiceForW D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hb : IsBlockedClass D z x y φ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
  have hO : {v | IsTranslate u v} ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ := ⟨u, hu, rfl⟩
  obtain ⟨f, hf, hpoly⟩ :=
    exists_polygon_of_isBlockedClass A hn hb A.isPath_complexStructurePath hO
  obtain ⟨φ₀, -, hreg, -, hempty, -⟩ := exists_unique_class_of_polygon A hR hn hp hp' hb hf hpoly
  obtain rfl : φ = φ₀ := by_contra fun hne =>
    Set.notMem_empty _ (hempty φ hb hne ▸ hO)
  exact hreg u hu

/-- **The counts and signs persist.**  Near the complex structure the signed blocked counts of a
rigid nice diagram are those at the complex structure, for every system. -/
theorem eventually_signedCount_eq_complexStructurePath (A : AnalyticData D) (hR : IsRigid D z)
    (hn : IsNiceForW D) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
        (torus (range ∘ D.upper))) (x y : D.Generator),
        o.signedCount K x y (IsBlockedClass D z x y) =
          o.signedCount (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) x y
            (IsBlockedClass D z x y) := by
  classical
  set J₀ := complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hJ₀ : A.IsPath J₀ := A.isPath_complexStructurePath
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, A.IsPath K := eventually_mem_nhdsWithin
  have := D.finite_generator
  let M := fun (x y : D.Generator)
      (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) =>
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ
  -- by a system for all tamed paths, for the generators one by one
  suffices key : ∀ x y : D.Generator,
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[𝒥] J₀, ∀ (õ : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
          (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
          IsBlockedClass D z x y φ →
            ∑ᶠ O ∈ M x y K φ, õ.diskSign K φ O = ∑ᶠ O ∈ M x y J₀ φ, õ.diskSign J₀ φ O by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => key x y, hmem]
      with K hK hKp o x y
    obtain ⟨õ, hõ⟩ := exists_tamed_extension_pointed o
    refine finsum_congr fun φ => ?_
    split_ifs with hφ
    · have h := hK x y õ φ hφ
      simp only [hõ K hKp, hõ J₀ hJ₀] at h
      exact h
    · rfl
  intro x y
  by_cases hex : ∃ φ f, IsBlockedClass D z x y φ ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)
  · obtain ⟨φ, f, hb, hf, hpoly⟩ := hex
    obtain ⟨φ₀, hb₀, hreg, hcard, hempty, hev⟩ := exists_unique_class_of_polygon A hR hn
      (p := 4) Orientation.two_lt_four Orientation.four_ne_top hb hf hpoly
    have hsign := eventually_forall_finsum_diskSign_eq_of_isPath A hJ₀ hb₀.isWFree_and_index.2
      (J := id) (hmem.mono fun K hK => isTamedPath_of_isPath hK)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hmem.mono fun K hK w hw =>
        isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hw.2.1 hw.2.2.2)
      hreg (Set.finite_of_ncard_pos (by rw [hcard]; exact one_pos))
      (hev.mono fun K hK => hK.1.trans hcard.symm)
    filter_upwards [hev, hsign] with K ⟨hK1, hKe⟩ hKs õ ψ hψ
    rcases eq_or_ne ψ φ₀ with rfl | hne
    · exact hKs (Set.finite_of_ncard_pos (by rw [id_eq, hK1]; exact one_pos)) õ
    · simp only [M]
      rw [hKe ψ hψ hne, hempty ψ hψ hne]
      simp
  · filter_upwards [hmem] with K hKp õ φ hφ
    have h0 : ∀ J, A.IsPath J → M x y J φ = ∅ := fun J hJ =>
      eq_empty_iff_forall_notMem.2 fun O hO =>
        let ⟨f, hf, hpoly⟩ := exists_polygon_of_isBlockedClass A hn hφ hJ hO
        hex ⟨φ, f, hφ, hf, hpoly⟩
    rw [h0 K hKp, h0 J₀ hJ₀]
    simp

/-- **The groups of the levels of a nice diagram at the complex structure.**  A path regular for
the hat complex of a rigid nice diagram gives in every level the group of the complex structure. -/
theorem nonempty_lineGroup_addEquiv_complexStructurePath (A : AnalyticData D) (hR : IsRigid D z)
    (hn : IsNiceForW D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hr : D.IsHatRegular p J)
    (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)))
    {L : D.Generator → ℤ} (hL : D.IsLevel z L) (b : ℤ) :
    Nonempty (lineGroup D z o J L b ≃+
      lineGroup D z o (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        L b) := by
  obtain ⟨O, hO, hOK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (eventually_signedCount_eq_complexStructurePath A hR hn)
  obtain ⟨J₁, hJ₁, hp₁, -, hr₁⟩ := A.exists_generic_near_complexStructure
    (A.holdsForGenericPath_isMinusRegular hp hp') hO
  have h := hOK ⟨hJ₁, hp₁⟩
  obtain ⟨e₁⟩ := nonempty_lineGroup_addEquiv_of_isRigid (P := ⟨D, z⟩) hR hp hp' o hJ hr hp₁
    hr₁.isHatRegular hL b
  have he₂ := nonempty_lineGroup_addEquiv_of_entries (P := ⟨D, z⟩) (Q := ⟨D, z⟩) (o := o) (o' := o)
    (J := J₁) (J' := complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
    hL hL (Equiv.refl _) (fun _ => 1) (κ := 0) (fun _ => (add_zero _).symm)
    (fun x y => by simpa using (h o x y).symm) b
  rw [add_zero] at he₂
  exact ⟨e₁.trans he₂.some⟩

end FarFloer.Signs

end
